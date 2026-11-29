# steam_parser_http.py
import requests
import json
import time
import re
from typing import List, Dict, Optional, Tuple, Any
from dataclasses import dataclass
from datetime import datetime
from urllib.parse import quote, urlencode
import threading
import os
import queue
import subprocess
import platform
import hashlib
import random
from collections import deque

@dataclass
class Config:
    """Класс для хранения конфигурации"""
    # Задержки
    page_delay: float = 6.0          # Задержка между страницами одного оружия
    sticker_delay: float = 1.0       # Задержка между запросами цен стикеров
    weapon_delay: float = 8.0        # Задержка между разными оружиями
    retry_delay_base: float = 8.0
    
    max_attempts: int = 3
    max_proxy_failures: int = 3
    request_timeout: int = 25
    max_pages_per_weapon: int = 50
    max_items_to_process: int = 2000
    
    num_threads: int = 24
    
    proxies_file: str = "proxies.txt"
    stickers_cache_file: str = "stickers_cache.json"
    results_dir: str = "results"
    cookies_file: str = "steam_cookies.json"
    weapons_min_price_file: str = "weapons_min_price.json"
    
    # Фильтры по цене оружия
    min_weapon_price: float = 0.07
    max_weapon_price: float = 6.00
    
    high_price_multiplier: float = 10.0
    min_sticker_price_for_percent: float = 0.4
    min_discount_for_notification: float = 5.0
    
    steam_currency_id: int = 1
    currency_symbol: str = "$"
    
    requests_per_proxy: int = 12
    proxy_cooldown: float = 5.0
    proxy_success_cooldown: float = 0.3
    min_request_delay: float = 0.15
    max_request_delay: float = 0.5


@dataclass
class StickerWeapon:
    asset_id: str
    weapon_name: str
    weapon_price: str
    weapon_numeric_price: float
    weapon_min_price: float
    float_value: Optional[float]
    stickers: List[str]
    sticker_prices: List[str]
    sticker_numeric_prices: List[float]
    sticker_percent_prices: List[float]
    sticker_percents: List[int]
    pattern_id: Optional[int]
    custom_name: Optional[str]
    page_number: int
    item_position: int
    total_stickers_price: float
    total_percent_price: float
    total_calculated_price: float
    price_ratio_percent: float
    discount_percent: float
    steam_market_url: str
    timestamp: datetime
    is_stattrak: bool = False
    thread_id: int = 0
    stop_reason: str = ""


class ProxyManager:
    """Управляет пулом прокси с учетом лимитов и кулдаунов. Поддерживает циклическое переиспользование."""
    
    def __init__(self, proxies: List[str], requests_per_proxy: int = 12, success_cooldown: float = 0.3):
        self.requests_per_proxy = requests_per_proxy
        self.success_cooldown = success_cooldown
        self.proxies = []
        self.proxy_index = 0  # Для циклического обхода
        
        for proxy_str in proxies:
            if '@' in proxy_str:
                auth_part, host_part = proxy_str.split('@')
                if ':' in auth_part:
                    username, password = auth_part.split(':')
                    if ':' in host_part:
                        host, port = host_part.split(':')
                        self.proxies.append({
                            'original': proxy_str,
                            'host': host,
                            'port': port,
                            'username': username,
                            'password': password,
                            'url': f"http://{quote(username, safe='')}:{quote(password, safe='')}@{host}:{port}",
                            'requests_count': 0,
                            'last_used': 0,
                            'is_active': True,
                            'failures': 0,
                            'cooldown_until': 0,
                            'total_requests': 0  # Общее количество запросов через этот прокси
                        })
        
        self.lock = threading.Lock()
        print(f"✅ Загружено {len(self.proxies)} прокси в менеджер (циклическое использование)")
    
    def get_proxy(self) -> Optional[Dict]:
        """Получает доступный прокси с учетом лимитов. Циклически перебирает все прокси."""
        with self.lock:
            current_time = time.time()
            
            # Проверяем, есть ли активные прокси
            active_proxies = [p for p in self.proxies if p['is_active']]
            
            if not active_proxies:
                print("⚠️ Все прокси отключены! Ожидание и повторная активация...")
                # Пытаемся восстановить все прокси
                for proxy in self.proxies:
                    proxy['is_active'] = True
                    proxy['failures'] = 0
                    proxy['cooldown_until'] = 0
                    proxy['requests_count'] = 0
                active_proxies = self.proxies
            
            # Ищем прокси с учетом кулдауна
            available = []
            for proxy in active_proxies:
                if current_time >= proxy['cooldown_until']:
                    if proxy['requests_count'] < self.requests_per_proxy:
                        available.append(proxy)
            
            # Если все прокси достигли лимита запросов - сбрасываем счетчики
            if not available:
                print("🔄 Все прокси достигли лимита запросов. Сброс счетчиков...")
                for proxy in active_proxies:
                    proxy['requests_count'] = 0
                    proxy['cooldown_until'] = 0
                available = active_proxies.copy()
            
            if not available:
                return None
            
            # Циклический выбор прокси
            start_index = self.proxy_index % len(available)
            for i in range(len(available)):
                idx = (start_index + i) % len(available)
                proxy = available[idx]
                if proxy['is_active'] and current_time >= proxy['cooldown_until']:
                    proxy['requests_count'] += 1
                    proxy['total_requests'] += 1
                    proxy['last_used'] = current_time
                    self.proxy_index += 1
                    return proxy
            
            return None
    
    def mark_failure(self, proxy: Dict):
        """Отмечает неудачный запрос через прокси"""
        with self.lock:
            proxy['failures'] += 1
            if proxy['failures'] >= 3:
                proxy['is_active'] = False
                print(f"❌ Прокси {proxy['host']}:{proxy['port']} отключен (3 ошибки)")
                # Пытаемся найти альтернативу
                self._try_reactivate_proxies()
            else:
                proxy['cooldown_until'] = time.time() + 60
    
    def _try_reactivate_proxies(self):
        """Пытается реактивировать прокси после некоторого времени"""
        current_time = time.time()
        for proxy in self.proxies:
            if not proxy['is_active']:
                # Если прошло больше 5 минут, пробуем реактивировать
                if current_time - proxy['last_used'] > 300:
                    proxy['is_active'] = True
                    proxy['failures'] = 0
                    proxy['cooldown_until'] = 0
                    print(f"🔄 Прокси {proxy['host']}:{proxy['port']} реактивирован")
    
    def mark_success(self, proxy: Dict):
        """Отмечает успешный запрос через прокси"""
        with self.lock:
            proxy['failures'] = 0
            proxy['cooldown_until'] = time.time() + self.success_cooldown
    
    def get_stats(self) -> Dict:
        """Возвращает статистику по прокси"""
        with self.lock:
            active = sum(1 for p in self.proxies if p['is_active'])
            total = len(self.proxies)
            total_requests = sum(p['total_requests'] for p in self.proxies)
            return {
                'total': total,
                'active': active,
                'inactive': total - active,
                'total_requests': total_requests
            }


class SteamCookieManager:
    """Управление cookies для Steam"""
    
    BROWSER_COOKIES = (
        'bMarketOptOut=1; '
        'timezoneOffset=10800,0; '
        'Steam_Language=english; '
        'timezoneName=Europe%2FMoscow'
    )
    
    BROWSER_HEADERS = {
        'accept': 'text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,image/apng,*/*;q=0.8,application/signed-exchange;v=b3;q=0.7',
        'accept-language': 'ru-RU,ru;q=0.9,en-US;q=0.8,en;q=0.7',
        'sec-ch-ua': '"Google Chrome";v="149", "Chromium";v="149", "Not)A;Brand";v="24"',
        'sec-ch-ua-mobile': '?0',
        'sec-ch-ua-platform': '"macOS"',
        'sec-fetch-dest': 'document',
        'sec-fetch-mode': 'navigate',
        'sec-fetch-site': 'same-origin',
        'sec-fetch-user': '?1',
        'upgrade-insecure-requests': '1',
        'referer': 'https://steamcommunity.com/market/',
        'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/149.0.0.0 Safari/537.36'
    }
    
    def __init__(self, cookies_file: str):
        self.cookies_file = cookies_file
        self.lock = threading.Lock()
        
    def load_cookies(self, session: requests.Session) -> bool:
        """Загружает cookies из файла или использует встроенные"""
        try:
            if os.path.exists(self.cookies_file):
                with open(self.cookies_file, 'r', encoding='utf-8') as f:
                    cookies_data = json.load(f)
                
                for cookie in cookies_data:
                    if 'name' in cookie and 'value' in cookie:
                        session.cookies.set(
                            cookie['name'],
                            cookie['value'],
                            domain=cookie.get('domain', '.steamcommunity.com'),
                            path=cookie.get('path', '/')
                        )
                
                return True
            
            self.set_browser_cookies(session)
            return True
                
        except Exception:
            self.set_browser_cookies(session)
            return False
    
    def set_browser_cookies(self, session: requests.Session):
        """Устанавливает cookies из браузера"""
        for cookie in self.BROWSER_COOKIES.split('; '):
            if '=' in cookie:
                name, value = cookie.split('=', 1)
                session.cookies.set(name, value, domain='.steamcommunity.com', path='/')
        
        for key, value in self.BROWSER_HEADERS.items():
            session.headers[key] = value


class SystemNotifier:
    def __init__(self):
        self.system = platform.system()
    
    def send_notification(self, title: str, message: str, subtitle: str = ""):
        try:
            if self.system == "Darwin":
                script = f'display notification "{message}" with title "{title}"'
                if subtitle:
                    script = f'display notification "{message}" with title "{title}" subtitle "{subtitle}"'
                subprocess.run(["osascript", "-e", script], capture_output=True, text=True)
                return True
            elif self.system == "Linux":
                subprocess.run(["notify-send", title, message], capture_output=True)
                return True
            elif self.system == "Windows":
                print(f"\n🔔 Уведомление: {title} - {message}")
                return True
            return False
        except Exception:
            return False
    
    def send_item_notification(self, weapon: StickerWeapon, config: Config):
        if weapon.discount_percent >= config.min_discount_for_notification:
            title = f"🎯 НОВЫЙ ПРЕДМЕТ!"
            message = f"{weapon.weapon_name} | Скидка: {weapon.discount_percent}%"
            subtitle = f"Цена: {weapon.weapon_price} | Оценка: ${weapon.total_calculated_price:,.2f}"
            self.send_notification(title, message, subtitle)
            return True
        return False


class FoundItemsTracker:
    """Отслеживает найденные предметы для предотвращения дублирования"""
    
    def __init__(self, file_path: str):
        self.file_path = file_path
        self.found_items = {}  # ключ: weapon_name|float_value
        self.lock = threading.Lock()
        self.load_from_file()
    
    def _generate_key(self, weapon_name: str, float_value: Optional[float]) -> str:
        """Генерирует уникальный ключ для предмета на основе имени и float"""
        if float_value is not None:
            float_str = f"{float_value:.12f}"  # Полная точность float
        else:
            float_str = "nofloat"
        return f"{weapon_name}|{float_str}"
    
    def load_from_file(self):
        """Загружает уже найденные предметы из файла"""
        with self.lock:
            self.found_items = {}
            
            if not os.path.exists(self.file_path):
                return
            
            try:
                with open(self.file_path, 'r', encoding='utf-8') as f:
                    content = f.read()
                
                # Ищем все блоки с предметами
                blocks = re.findall(r'={80}\n\[НАЙДЕН\] (.*?)\n-{80}\n', content, re.DOTALL)
                
                for block in blocks:
                    # Извлекаем имя оружия и float
                    weapon_match = re.search(r'Оружие: (.+)', block)
                    float_match = re.search(r'Float:\s*([\d.]+)', block)
                    
                    if weapon_match:
                        weapon_name = weapon_match.group(1).strip()
                        float_value = float(float_match.group(1)) if float_match else None
                        
                        key = self._generate_key(weapon_name, float_value)
                        self.found_items[key] = True
                
            except Exception as e:
                print(f"⚠️ Ошибка при загрузке найденных предметов: {e}")
    
    def is_duplicate(self, weapon_name: str, float_value: Optional[float]) -> bool:
        """Проверяет, есть ли уже такой предмет в файле"""
        key = self._generate_key(weapon_name, float_value)
        with self.lock:
            return key in self.found_items
    
    def add_item(self, weapon_name: str, float_value: Optional[float]):
        """Добавляет предмет в список найденных"""
        key = self._generate_key(weapon_name, float_value)
        with self.lock:
            self.found_items[key] = True


class ThreadSafeSteamStickerParser:
    """Потокобезопасный парсер Steam Market с HTTP прокси"""
    
    def __init__(self, config: Config):
        self.config = config
        
        self.cookie_manager = SteamCookieManager(self.config.cookies_file)
        self.system_notifier = SystemNotifier()
        
        # Загружаем базу минимальных цен оружий
        self.weapons_min_price_db = self.load_weapons_min_price_db()
        
        # Формируем список оружий для парсинга из базы с фильтром по цене
        self.weapon_names = self.get_filtered_weapons_from_db()
        
        if not self.weapon_names:
            print(f"❌ Нет оружий в диапазоне цен ${self.config.min_weapon_price} - ${self.config.max_weapon_price}")
            print(f"   Всего в базе: {len(self.weapons_min_price_db)} оружий")
            return
        
        # Создаем пул оружий в виде deque для циклического обхода
        self.weapon_pool = deque()
        for name in self.weapon_names:
            is_stattrak = "StatTrak™" in name
            self.weapon_pool.append({
                'name': name,
                'is_stattrak': is_stattrak,
                'min_price': self.weapons_min_price_db.get(name, 0.01)
            })
        
        self.proxy_list = self.load_proxies_from_file()
        self.proxy_manager = ProxyManager(
            self.proxy_list,
            requests_per_proxy=self.config.requests_per_proxy,
            success_cooldown=self.config.proxy_success_cooldown
        )
        
        self.stickers_cache = self.load_stickers_cache()
        
        self.thread_sessions: Dict[int, Dict] = {}
        self.thread_sessions_lock = threading.Lock()
        
        self.sticker_weapons = []
        self.sticker_weapons_lock = threading.Lock()
        self.weapon_price_cache = {}
        self.weapon_price_cache_lock = threading.Lock()
        self.stickers_cache_lock = threading.Lock()
        
        self.stickers_cache_dirty = False
        self.last_cache_save_time = time.time()
        self.cache_save_interval = 60
        
        self.error_429_count = 0
        self.error_429_count_lock = threading.Lock()
        
        self.total_items_found = 0
        self.total_items_found_lock = threading.Lock()
        
        self.stop_parsing = False
        self.threads_running = []
        self.threads_running_lock = threading.Lock()
        self.pool_lock = threading.Lock()
        
        if not os.path.exists(self.config.results_dir):
            os.makedirs(self.config.results_dir)
        
        self.start_cache_saver()
        
        # Файл для предметов со скидкой
        self.found_items_file = os.path.join(self.config.results_dir, "found_items.txt")
        
        # Трекер найденных предметов
        self.found_tracker = FoundItemsTracker(self.found_items_file)
        
        if not os.path.exists(self.found_items_file):
            with open(self.found_items_file, 'w', encoding='utf-8') as f:
                f.write("=" * 80 + "\n")
                f.write(f"НАЙДЕННЫЕ ПРЕДМЕТЫ СО СКИДКОЙ ≥ {self.config.min_discount_for_notification}%\n")
                f.write(f"Создан: {datetime.now().strftime('%Y-%m-%d %H:%M:%S')}\n")
                f.write("=" * 80 + "\n\n")
        else:
            print(f"📄 Файл результатов уже существует: {self.found_items_file}")
        
        print(f"\n📊 Инициализация:")
        print(f"  • Загружено прокси: {len(self.proxy_list)}")
        print(f"  • Диапазон цен оружий: ${self.config.min_weapon_price} - ${self.config.max_weapon_price}")
        print(f"  • Оружий в диапазоне: {len(self.weapon_names)} из {len(self.weapons_min_price_db)}")
        print(f"  • Мин. цена для % стикера: ${self.config.min_sticker_price_for_percent}")
        print(f"  • Мин. скидка для уведомления: {self.config.min_discount_for_notification}%")
        print(f"  • Потоков: {self.config.num_threads}")
        print(f"  • Макс. страниц на оружие: {self.config.max_pages_per_weapon}")
        print(f"  • Макс. предметов на оружие: {self.config.max_items_to_process}")
        print(f"  • Множитель цены для остановки: {self.config.high_price_multiplier}x")
        print(f"  • Циклический пул оружий: ВКЛЮЧЕН")
        print(f"  • Проверка дублирования по Float: ВКЛЮЧЕНА")
        print(f"  • Сохранение: ТОЛЬКО уникальные предметы со скидкой")
        print(f"\n⏱ Задержки:")
        print(f"  • Между страницами: {self.config.page_delay}с")
        print(f"  • Между стикерами: {self.config.sticker_delay}с")
        print(f"  • Между оружиями: {self.config.weapon_delay}с")
    
    def load_weapons_min_price_db(self) -> Dict[str, float]:
        """Загружает базу минимальных цен оружий из JSON файла"""
        db = {}
        try:
            if os.path.exists(self.config.weapons_min_price_file):
                with open(self.config.weapons_min_price_file, 'r', encoding='utf-8') as f:
                    data = json.load(f)
                    for weapon_name, price_data in data.items():
                        if isinstance(price_data, dict):
                            numeric_price = price_data.get('numeric_price', 0)
                            if numeric_price > 0:
                                db[weapon_name] = numeric_price
                        elif isinstance(price_data, (int, float)):
                            db[weapon_name] = float(price_data)
                print(f"✅ Загружено {len(db)} минимальных цен оружий из {self.config.weapons_min_price_file}")
            else:
                print(f"⚠️ Файл {self.config.weapons_min_price_file} не найден")
        except Exception as e:
            print(f"⚠️ Ошибка при загрузке базы минимальных цен: {e}")
        return db
    
    def get_filtered_weapons_from_db(self) -> List[str]:
        """Фильтрует оружия из базы по цене. Сортирует от самых дешевых к дорогим."""
        filtered = []
        
        for weapon_name, price in self.weapons_min_price_db.items():
            if self.config.min_weapon_price <= price <= self.config.max_weapon_price:
                filtered.append(weapon_name)
        
        filtered.sort(key=lambda x: self.weapons_min_price_db[x])
        
        print(f"📊 Отфильтровано {len(filtered)} оружий в диапазоне ${self.config.min_weapon_price} - ${self.config.max_weapon_price}")
        
        if filtered:
            sample_count = min(5, len(filtered))
            print(f"  🪙 Самые дешевые: {', '.join(filtered[:sample_count])}")
            if len(filtered) > sample_count:
                print(f"  ... и еще {len(filtered) - sample_count} оружий")
                print(f"  💎 Самые дорогие: {', '.join(filtered[-3:])}")
        
        return filtered
    
    def get_next_weapon(self) -> Optional[Dict]:
        """Получает следующее оружие из пула (циклически)"""
        with self.pool_lock:
            if not self.weapon_pool:
                return None
            weapon = self.weapon_pool.popleft()
            # Возвращаем в конец очереди
            self.weapon_pool.append(weapon)
            return weapon.copy()
    
    def get_weapon_min_price(self, weapon_name: str) -> float:
        """Получает минимальную цену оружия из базы"""
        return self.weapons_min_price_db.get(weapon_name, 0.01)
    
    def start_cache_saver(self):
        def cache_saver():
            while True:
                time.sleep(30)
                try:
                    current_time = time.time()
                    with self.stickers_cache_lock:
                        if self.stickers_cache_dirty or (current_time - self.last_cache_save_time > self.cache_save_interval):
                            self._save_stickers_cache_unsafe()
                            self.stickers_cache_dirty = False
                            self.last_cache_save_time = current_time
                except Exception:
                    pass
        
        self.cache_saver_thread = threading.Thread(target=cache_saver, daemon=True)
        self.cache_saver_thread.start()
    
    def load_stickers_cache(self) -> Dict[str, Tuple[str, float]]:
        """Загружает кэш стикеров из файла"""
        cache = {}
        try:
            if os.path.exists(self.config.stickers_cache_file):
                with open(self.config.stickers_cache_file, 'r', encoding='utf-8') as f:
                    data = json.load(f)
                    for sticker_name, price_data in data.items():
                        cache[sticker_name] = (price_data['original_price'], price_data['numeric_price'])
                print(f"✅ Загружено {len(cache)} стикеров из кэша")
            else:
                print(f"📄 Файл кэша стикеров не найден, будет создан новый")
        except Exception as e:
            print(f"⚠️ Ошибка при загрузке кэша стикеров: {e}")
        return cache
    
    def _save_stickers_cache_unsafe(self):
        """Сохраняет кэш стикеров"""
        try:
            existing_cache = {}
            if os.path.exists(self.config.stickers_cache_file):
                try:
                    with open(self.config.stickers_cache_file, 'r', encoding='utf-8') as f:
                        existing_cache = json.load(f)
                except:
                    existing_cache = {}
            
            for sticker_name, (original_price, numeric_price) in self.stickers_cache.items():
                if sticker_name not in existing_cache:
                    existing_cache[sticker_name] = {
                        'original_price': original_price,
                        'numeric_price': numeric_price,
                        'last_updated': datetime.now().isoformat()
                    }
                else:
                    existing_cache[sticker_name]['original_price'] = original_price
                    existing_cache[sticker_name]['numeric_price'] = numeric_price
                    existing_cache[sticker_name]['last_updated'] = datetime.now().isoformat()
            
            with open(self.config.stickers_cache_file, 'w', encoding='utf-8') as f:
                json.dump(existing_cache, f, indent=2, ensure_ascii=False)
        except Exception as e:
            print(f"⚠️ Ошибка при сохранении кэша стикеров: {e}")
    
    def save_stickers_cache(self):
        with self.stickers_cache_lock:
            self._save_stickers_cache_unsafe()
            self.stickers_cache_dirty = False
            self.last_cache_save_time = time.time()
    
    def load_proxies_from_file(self) -> List[str]:
        """Загружает список прокси"""
        try:
            if not os.path.exists(self.config.proxies_file):
                print(f"⚠️ Файл {self.config.proxies_file} не найден")
                return []
            
            with open(self.config.proxies_file, 'r', encoding='utf-8') as f:
                proxies = [line.strip() for line in f if line.strip() and not line.startswith('#')]
            
            print(f"✅ Загружено {len(proxies)} прокси из файла")
            return proxies
        except Exception as e:
            print(f"❌ Ошибка при загрузке прокси: {e}")
            return []
    
    def create_session(self, proxy: Dict = None) -> requests.Session:
        """Создает сессию с прокси"""
        session = requests.Session()
        
        for key, value in SteamCookieManager.BROWSER_HEADERS.items():
            session.headers[key] = value
        
        self.cookie_manager.set_browser_cookies(session)
        
        if proxy:
            proxies = {
                'http': proxy['url'],
                'https': proxy['url']
            }
            session.proxies.update(proxies)
            session.proxy_data = proxy
        
        return session
    
    def _get_thread_session(self, thread_id: int, proxy: Dict) -> requests.Session:
        """Переиспользует HTTP-сессию потока для одного прокси"""
        proxy_key = f"{proxy['host']}:{proxy['port']}"
        with self.thread_sessions_lock:
            entry = self.thread_sessions.get(thread_id)
            if entry is None or entry['proxy_key'] != proxy_key:
                if entry:
                    entry['session'].close()
                self.thread_sessions[thread_id] = {
                    'session': self.create_session(proxy),
                    'proxy_key': proxy_key
                }
            return self.thread_sessions[thread_id]['session']
    
    def make_request(self, url: str, thread_id: int) -> Optional[requests.Response]:
        """Делает запрос через менеджер прокси с задержкой"""
        
        time.sleep(random.uniform(self.config.min_request_delay, self.config.max_request_delay))
        
        for attempt in range(self.config.max_attempts):
            proxy = self.proxy_manager.get_proxy()
            if not proxy:
                print(f"⚠️ Поток {thread_id}: нет доступных прокси, ожидание...")
                time.sleep(5)
                continue
            
            session = self._get_thread_session(thread_id, proxy)
            
            try:
                response = session.get(url, timeout=self.config.request_timeout)
                
                if response.status_code == 200:
                    self.proxy_manager.mark_success(proxy)
                    return response
                    
                elif response.status_code == 429:
                    self.proxy_manager.mark_failure(proxy)
                    with self.error_429_count_lock:
                        self.error_429_count += 1
                    print(f"  🚫 Поток {thread_id}: 429 - прокси {proxy['host']}:{proxy['port']} заблокирован")
                    if attempt < self.config.max_attempts - 1:
                        time.sleep(5)
                    continue
                    
                elif response.status_code == 403:
                    self.proxy_manager.mark_failure(proxy)
                    print(f"  🚫 Поток {thread_id}: 403 - доступ запрещен через {proxy['host']}:{proxy['port']}")
                    continue
                    
                else:
                    self.proxy_manager.mark_failure(proxy)
                    if attempt < self.config.max_attempts - 1:
                        time.sleep(2)
                    continue
                    
            except requests.exceptions.RequestException as e:
                self.proxy_manager.mark_failure(proxy)
                with self.thread_sessions_lock:
                    entry = self.thread_sessions.pop(thread_id, None)
                    if entry:
                        entry['session'].close()
                if attempt < self.config.max_attempts - 1:
                    time.sleep(2)
                continue
        
        return None
    
    def _fetch_sticker_price_network(self, sticker_name: str, thread_id: int) -> Tuple[str, float]:
        market_hash_name = f"Sticker | {sticker_name}"
        encoded_name = quote(market_hash_name, safe='')
        url = f"https://steamcommunity.com/market/listings/730/{encoded_name}/render/?query=&start=0&count=1&country=US&language=english&currency=1"
        
        response = self.make_request(url, thread_id)
        if not response:
            return ("$ 0", 0.0)
        
        try:
            data = response.json()
            if data.get('success'):
                listinginfo = data.get('listinginfo', {})
                if listinginfo:
                    first_listing = next(iter(listinginfo.values()))
                    if isinstance(first_listing, dict):
                        converted_price = first_listing.get('converted_price', 0)
                        converted_fee = first_listing.get('converted_fee', 0)
                        total_price = (converted_price + converted_fee) / 100
                        if total_price > 0:
                            return (f"$ {total_price:,.2f}", total_price)
        except Exception:
            pass
        
        return ("$ 0", 0.0)
    
    def get_sticker_price(self, sticker_name: str, thread_id: int) -> Tuple[str, float]:
        with self.stickers_cache_lock:
            if sticker_name in self.stickers_cache:
                return self.stickers_cache[sticker_name]
        
        original_price, numeric_price = self._fetch_sticker_price_network(sticker_name, thread_id)
        if numeric_price > 0:
            with self.stickers_cache_lock:
                self.stickers_cache[sticker_name] = (original_price, numeric_price)
                self.stickers_cache_dirty = True
        return original_price, numeric_price
    
    def resolve_sticker_prices(self, stickers: List[str], thread_id: int) -> Tuple[List[str], List[float], List[float], List[int]]:
        """Получает цены всех стикеров"""
        sticker_counts = self.get_sticker_counts(stickers)
        original_prices = []
        numeric_prices = []
        percent_prices = []
        percents = []
        
        for sticker in stickers:
            from_cache = False
            with self.stickers_cache_lock:
                if sticker in self.stickers_cache:
                    original_price, numeric_price = self.stickers_cache[sticker]
                    from_cache = True
            
            if not from_cache:
                original_price, numeric_price = self._fetch_sticker_price_network(sticker, thread_id)
                if numeric_price > 0:
                    with self.stickers_cache_lock:
                        self.stickers_cache[sticker] = (original_price, numeric_price)
                        self.stickers_cache_dirty = True
                # Задержка между запросами цен стикеров
                time.sleep(self.config.sticker_delay)
            
            percent_price, percent = self.calculate_sticker_percent(numeric_price, sticker, sticker_counts)
            original_prices.append(original_price)
            numeric_prices.append(numeric_price)
            percent_prices.append(percent_price)
            percents.append(percent)
        
        return original_prices, numeric_prices, percent_prices, percents
    
    def weapon_name_to_url(self, weapon_name: str, start: int = 0, count: int = 10) -> str:
        encoded_name = quote(weapon_name, safe='')
        return f"https://steamcommunity.com/market/listings/730/{encoded_name}/render/?query=&start={start}&count={count}&country=US&language=english&currency={self.config.steam_currency_id}"
    
    def create_steam_market_url(self, weapon_name: str, stickers: List[str]) -> str:
        encoded_weapon_name = quote(weapon_name, safe='')
        base_url = f"https://steamcommunity.com/market/listings/730/{encoded_weapon_name}"
        
        if stickers:
            all_stickers = ", ".join(stickers)
            params = {'filter': all_stickers}
            return f"{base_url}?{urlencode(params)}"
        
        return base_url
    
    def get_sticker_percent(self, count: int) -> int:
        if count == 1:
            return 10
        elif count == 2:
            return 15
        elif count >= 3:
            return 20
        return 0
    
    def calculate_sticker_percent(self, price: float, sticker_name: str, sticker_counts: Dict[str, int]) -> Tuple[float, int]:
        if price >= self.config.min_sticker_price_for_percent:
            count = sticker_counts.get(sticker_name, 1)
            percent = self.get_sticker_percent(count)
            return round(price * (percent / 100), 9), percent
        return 0.0, 0
    
    def calculate_price_ratio_percent(self, weapon_price: float, calculated_price: float) -> Tuple[float, float]:
        if calculated_price > 0:
            price_ratio = round((weapon_price / calculated_price) * 100, 2)
            discount_percent = round(100 - price_ratio, 2)
            return price_ratio, discount_percent
        return 0.0, 0.0
    
    def extract_stickers_simple(self, html_content: str) -> List[str]:
        stickers = []
        
        img_pattern = r'<img[^>]*title="Sticker:\s*([^"]+)"[^>]*>'
        img_matches = re.findall(img_pattern, html_content, re.IGNORECASE)
        
        if img_matches:
            stickers = [match.strip() for match in img_matches]
        
        if not stickers:
            clean_text = re.sub(r'<[^>]+>', ' ', html_content)
            clean_text = re.sub(r'\s+', ' ', clean_text).strip()
            
            sticker_match = re.search(r'Sticker:\s*(.+)', clean_text, re.IGNORECASE)
            if sticker_match:
                sticker_text = sticker_match.group(1)
                parts = sticker_text.split(',')
                stickers = [part.strip() for part in parts if part.strip()]
        
        return stickers
    
    def get_sticker_counts(self, stickers: List[str]) -> Dict[str, int]:
        counts = {}
        for sticker in stickers:
            counts[sticker] = counts.get(sticker, 0) + 1
        return counts
    
    def get_weapon_price_from_results(self, results_html: str, asset_id: str) -> Tuple[str, float]:
        with self.weapon_price_cache_lock:
            if asset_id in self.weapon_price_cache:
                return self.weapon_price_cache[asset_id]
        
        original_price = "$ 0"
        numeric_price = 0.0
        
        try:
            all_listings = re.findall(r'listing_\d+', results_html)
            all_prices = re.findall(r'<span class="market_listing_price market_listing_price_with_fee">\s*([^<]+?)\s*</span>', results_html)
            
            asset_position = results_html.find(asset_id)
            if asset_position != -1 and all_prices:
                listings_before = re.findall(r'listing_\d+', results_html[:asset_position])
                item_index = len(listings_before)
                
                if item_index < len(all_prices):
                    original_price = all_prices[item_index].strip()
                    price_str = original_price.replace('$', '').replace('USD', '').replace(',', '').strip()
                    try:
                        numeric_price = float(price_str)
                    except:
                        numeric_price = 0.0
        
        except Exception:
            pass
        
        result = (original_price, numeric_price)
        with self.weapon_price_cache_lock:
            self.weapon_price_cache[asset_id] = result
        
        return result
    
    def save_found_item(self, weapon: StickerWeapon):
        """Сохраняет предмет только если скидка >= порога и нет дубликата по Float"""
        
        # Проверяем скидку
        if weapon.discount_percent < self.config.min_discount_for_notification:
            return False
        
        # Проверяем дубликат по Float
        if self.found_tracker.is_duplicate(weapon.weapon_name, weapon.float_value):
            return False
        
        # Добавляем в трекер
        self.found_tracker.add_item(weapon.weapon_name, weapon.float_value)
        
        try:
            with open(self.found_items_file, 'a', encoding='utf-8') as f:
                f.write("=" * 80 + "\n")
                f.write(f"[НАЙДЕН] {weapon.timestamp.strftime('%Y-%m-%d %H:%M:%S')}\n")
                weapon_type = "StatTrak™" if weapon.is_stattrak else "Обычная"
                f.write(f"Тип: {weapon_type}\n")
                f.write(f"Оружие: {weapon.weapon_name}\n")
                f.write(f"Цена: {weapon.weapon_price}\n")
                f.write(f"Минимальная цена: ${weapon.weapon_min_price:,.2f}\n")
                f.write(f"Расчетная стоимость: ${weapon.total_calculated_price:,.2f}\n")
                f.write(f"Скидка: {weapon.discount_percent}%\n")
                if weapon.float_value is not None:
                    # Полный float без сокращения
                    f.write(f"Float: {weapon.float_value:.12f}\n")
                else:
                    f.write(f"Float: Нет\n")
                if weapon.pattern_id:
                    f.write(f"Pattern ID: {weapon.pattern_id}\n")
                if weapon.custom_name:
                    f.write(f"Кастомное имя: {weapon.custom_name}\n")
                f.write(f"Стикеры:\n")
                for sticker, price, percent_price, percent in zip(
                    weapon.stickers, 
                    weapon.sticker_prices, 
                    weapon.sticker_percent_prices,
                    weapon.sticker_percents
                ):
                    if percent_price > 0:
                        f.write(f"  - {sticker}: {price} ({percent}%: ${percent_price:.2f})\n")
                    else:
                        f.write(f"  - {sticker}: {price} (цена ниже порога)\n")
                f.write(f"Ссылка: {weapon.steam_market_url}\n")
                f.write("-" * 80 + "\n\n")
            
            self.system_notifier.send_item_notification(weapon, self.config)
            print(f"💾 СОХРАНЕН: {weapon.weapon_name} (Float: {weapon.float_value:.12f}, скидка {weapon.discount_percent}%)")
            return True
        except Exception as e:
            print(f"⚠️ Ошибка при сохранении: {e}")
            return False
    
    def parse_weapon_in_thread(self, weapon_info: Dict, thread_id: int) -> int:
        """Парсит одно оружие. Возвращает количество найденных предметов."""
        weapon_name = weapon_info['name']
        is_stattrak = weapon_info['is_stattrak']
        weapon_min_price = weapon_info['min_price']
        
        weapon_display_name = f"{'[StatTrak™] ' if is_stattrak else ''}{weapon_name}"
        
        print(f"\n🔫 Поток {thread_id}: Парсинг {weapon_display_name} (мин. цена: ${weapon_min_price:.2f})")
        
        start = 0
        page_num = 1
        found_items_count = 0
        items_processed_total = 0
        should_stop_parsing = False
        stop_reason = ""
        
        try:
            while page_num <= self.config.max_pages_per_weapon and not should_stop_parsing:
                print(f"  📄 Поток {thread_id}: Страница {page_num} для {weapon_name}")
                
                url = self.weapon_name_to_url(weapon_name, start, 100)
                
                response = self.make_request(url, thread_id)
                if not response:
                    stop_reason = "Ошибка получения страницы"
                    break
                
                try:
                    data = response.json()
                except:
                    stop_reason = "Ошибка парсинга JSON"
                    break
                
                if not data.get('success'):
                    if page_num == 1:
                        time.sleep(self.config.page_delay * 2)
                        continue
                    else:
                        stop_reason = "Неуспешный ответ от сервера"
                        break
                
                items = {}
                
                if 'assets' in data:
                    assets_data = data.get('assets', [])
                    
                    if isinstance(assets_data, list) and len(assets_data) > 0:
                        for app_data in assets_data:
                            if isinstance(app_data, dict):
                                app_id = app_data.get('appid')
                                if app_id == 730:
                                    context_id = app_data.get('contextid')
                                    if context_id == '2' or str(context_id) == '2':
                                        items = app_data.get('items', {})
                                        break
                    
                    elif isinstance(assets_data, dict):
                        items = assets_data.get('730', {}).get('2', {})
                
                if not items and 'listinginfo' in data:
                    listinginfo = data.get('listinginfo', {})
                    if listinginfo:
                        items = {}
                        for listing_id, listing_data in listinginfo.items():
                            if isinstance(listing_data, dict):
                                asset_data = listing_data.get('asset', {})
                                asset_id = asset_data.get('id')
                                if asset_id:
                                    item_data = {
                                        'market_name': listing_data.get('market_name', weapon_name),
                                        'descriptions': listing_data.get('descriptions', []),
                                        'asset_properties': asset_data.get('asset_properties', [])
                                    }
                                    items[asset_id] = item_data
                
                if not items:
                    stop_reason = "Нет предметов на странице"
                    break
                
                results_html = data.get('results_html', '')
                listinginfo = data.get('listinginfo', {})
                
                if items_processed_total >= self.config.max_items_to_process:
                    stop_reason = f"Достигнут лимит предметов ({self.config.max_items_to_process})"
                    break
                
                for asset_id, item_data in items.items():
                    if not isinstance(item_data, dict):
                        continue
                    
                    if items_processed_total >= self.config.max_items_to_process:
                        stop_reason = f"Достигнут лимит предметов ({self.config.max_items_to_process})"
                        should_stop_parsing = True
                        break
                    
                    items_processed_total += 1
                    
                    weapon_listing_price = "$ 0"
                    weapon_numeric_listing_price = 0.0
                    
                    if results_html:
                        weapon_listing_price, weapon_numeric_listing_price = self.get_weapon_price_from_results(results_html, asset_id)
                    
                    if weapon_numeric_listing_price == 0 and listinginfo:
                        for listing_id, listing_data in listinginfo.items():
                            if isinstance(listing_data, dict):
                                listing_asset = listing_data.get('asset', {})
                                if str(listing_asset.get('id')) == str(asset_id):
                                    converted_price = listing_data.get('converted_price', 0)
                                    converted_fee = listing_data.get('converted_fee', 0)
                                    total_price_cents = converted_price + converted_fee
                                    weapon_numeric_listing_price = total_price_cents / 100
                                    if weapon_numeric_listing_price > 0:
                                        weapon_listing_price = f"$ {weapon_numeric_listing_price:,.2f}"
                                    break
                    
                    if weapon_numeric_listing_price == 0:
                        continue
                    
                    # Проверяем условие остановки: цена > минимальная * множитель
                    if weapon_min_price > 0 and weapon_numeric_listing_price > weapon_min_price * self.config.high_price_multiplier:
                        should_stop_parsing = True
                        stop_reason = f"Цена ${weapon_numeric_listing_price:.2f} > мин. ${weapon_min_price:.2f} × {self.config.high_price_multiplier}"
                        print(f"  ⏹ Поток {thread_id}: {stop_reason}")
                        break
                    
                    stickers = []
                    descriptions = item_data.get('descriptions', [])
                    
                    for desc in descriptions:
                        if isinstance(desc, dict) and desc.get('name') == 'sticker_info':
                            sticker_html = desc.get('value', '')
                            stickers = self.extract_stickers_simple(sticker_html)
                            break
                    
                    if not stickers:
                        continue
                    
                    found_items_count += 1
                    
                    float_value = None
                    pattern_id = None
                    custom_name = None
                    
                    asset_properties = item_data.get('asset_properties', [])
                    if asset_properties:
                        for prop in asset_properties:
                            if isinstance(prop, dict):
                                prop_id = prop.get('propertyid')
                                if prop_id == 2:
                                    try:
                                        float_value = float(prop.get('float_value', 0))
                                    except:
                                        pass
                                elif prop_id == 1:
                                    pattern_id = prop.get('int_value')
                                elif prop_id == 5:
                                    custom_name = prop.get('string_value')
                    
                    steam_market_url = self.create_steam_market_url(weapon_name, stickers)
                    
                    # Получаем цены стикеров
                    original_prices, numeric_prices, percent_prices, percents = self.resolve_sticker_prices(stickers, thread_id)
                    
                    total_percent_price = sum(percent_prices)
                    total_calculated_price = weapon_min_price + total_percent_price
                    
                    price_ratio_percent, discount_percent = self.calculate_price_ratio_percent(
                        weapon_numeric_listing_price, total_calculated_price
                    )
                    
                    weapon_data = StickerWeapon(
                        asset_id=asset_id,
                        weapon_name=weapon_name,
                        weapon_price=weapon_listing_price,
                        weapon_numeric_price=weapon_numeric_listing_price,
                        weapon_min_price=weapon_min_price,
                        float_value=float_value,
                        stickers=stickers,
                        sticker_prices=original_prices,
                        sticker_numeric_prices=numeric_prices,
                        sticker_percent_prices=percent_prices,
                        sticker_percents=percents,
                        pattern_id=pattern_id,
                        custom_name=custom_name,
                        page_number=page_num,
                        item_position=items_processed_total,
                        total_stickers_price=sum(numeric_prices),
                        total_percent_price=total_percent_price,
                        total_calculated_price=total_calculated_price,
                        price_ratio_percent=price_ratio_percent,
                        discount_percent=discount_percent,
                        steam_market_url=steam_market_url,
                        timestamp=datetime.now(),
                        is_stattrak=is_stattrak,
                        thread_id=thread_id,
                        stop_reason=stop_reason if should_stop_parsing else ""
                    )
                    
                    # Сохраняем только если скидка >= порога и нет дубликата
                    if self.save_found_item(weapon_data):
                        with self.total_items_found_lock:
                            self.total_items_found += 1
                    
                    with self.sticker_weapons_lock:
                        self.sticker_weapons.append(weapon_data)
                
                if should_stop_parsing:
                    break
                
                total_count = data.get('total_count', 0)
                start_pos = data.get('start', 0)
                
                has_more = len(items) >= 100 and (start_pos + 100) < total_count
                
                if not has_more:
                    stop_reason = "Достигнут конец списка"
                    break
                
                start += 100
                page_num += 1
                
                # Задержка между страницами
                time.sleep(self.config.page_delay)
        
        except Exception as e:
            stop_reason = f"Ошибка: {str(e)}"
        
        print(f"  ✅ Поток {thread_id}: Завершен {weapon_display_name} (найдено: {found_items_count}, причина: {stop_reason})")
        
        return found_items_count
    
    def thread_worker(self, thread_id: int):
        """Рабочий поток - постоянно берет оружия из пула и парсит их"""
        items_found_total = 0
        
        print(f"🔄 Поток {thread_id} запущен")
        
        while not self.stop_parsing:
            # Получаем следующее оружие из пула
            weapon_info = self.get_next_weapon()
            if not weapon_info:
                print(f"⚠️ Поток {thread_id}: пул оружий пуст")
                time.sleep(1)
                continue
            
            # Парсим оружие
            found = self.parse_weapon_in_thread(weapon_info, thread_id)
            items_found_total += found
            
            # Задержка между разными оружиями
            time.sleep(self.config.weapon_delay)
        
        print(f"✅ Поток {thread_id} завершил работу (всего найдено: {items_found_total})")
    
    def run(self):
        """Запускает парсер"""
        print("🚀 Запуск многопоточного парсера Steam Market...")
        print(f"📊 Настройки:")
        print(f"  • Диапазон цен оружий: ${self.config.min_weapon_price} - ${self.config.max_weapon_price}")
        print(f"  • Мин. скидка для уведомления: {self.config.min_discount_for_notification}%")
        print(f"  • Макс. страниц: {self.config.max_pages_per_weapon}")
        print(f"  • Макс. предметов: {self.config.max_items_to_process}")
        print(f"  • Множитель цены для остановки: {self.config.high_price_multiplier}x")
        print(f"  • Потоков: {self.config.num_threads}")
        print(f"  • Прокси: {self.proxy_manager.get_stats()['total']} шт")
        print(f"  • Оружий в пуле: {len(self.weapon_pool)}")
        print(f"📋 Циклический обход оружий: ВКЛЮЧЕН")
        print(f"📋 Циклическое использование прокси: ВКЛЮЧЕНО")
        print(f"🔍 Проверка дублирования по Float: ВКЛЮЧЕНА")
        print(f"💾 Сохранение: ТОЛЬКО уникальные предметы со скидкой ≥ {self.config.min_discount_for_notification}%")
        print(f"\n⏱ Задержки:")
        print(f"  • Между страницами: {self.config.page_delay}с")
        print(f"  • Между стикерами: {self.config.sticker_delay}с")
        print(f"  • Между оружиями: {self.config.weapon_delay}с")
        
        # Запускаем потоки
        threads = []
        for i in range(self.config.num_threads):
            t = threading.Thread(target=self.thread_worker, args=(i,))
            t.daemon = True
            t.start()
            threads.append(t)
            with self.threads_running_lock:
                self.threads_running.append(t)
        
        print(f"\n✅ Запущено {self.config.num_threads} потоков")
        print("🔄 Парсинг выполняется непрерывно...")
        print("⏹ Для остановки нажмите Ctrl+C\n")
        
        try:
            # Ожидаем завершения потоков (они работают бесконечно)
            for t in threads:
                t.join()
        except KeyboardInterrupt:
            print("\n\n⚠️ Получен сигнал остановки...")
            self.stop_parsing = True
            
            # Ждем завершения потоков
            print("⏳ Ожидаем завершения потоков...")
            for t in threads:
                t.join(timeout=3)
            
            # Сохраняем кэш
            self.save_stickers_cache()
            
            # Выводим статистику
            stats = self.proxy_manager.get_stats()
            print(f"\n📊 Статистика:")
            print(f"  • Всего найдено уникальных предметов: {self.total_items_found}")
            print(f"  • В кэше стикеров: {len(self.stickers_cache)}")
            print(f"  • Статус прокси: {stats['active']}/{stats['total']} активны")
            print(f"  • Всего запросов через прокси: {stats['total_requests']}")
            print(f"  • Ошибок 429: {self.error_429_count}")
            print("\n✅ Парсинг остановлен")


def main():
    config = Config(
        page_delay=6.0,          # Задержка между страницами
        sticker_delay=2.0,       # Задержка между запросами цен стикеров
        weapon_delay=8.0,        # Задержка между разными оружиями
        max_pages_per_weapon=50,
        max_items_to_process=2000,
        num_threads=15,
        proxies_file="proxies.txt",
        stickers_cache_file="stickers_cache.json",
        results_dir="results",
        cookies_file="steam_cookies.json",
        weapons_min_price_file="weapons_min_price.json",
        min_weapon_price=0.07,
        max_weapon_price=6.00,
        request_timeout=20,
        max_attempts=3,
        high_price_multiplier=10.0,
        min_sticker_price_for_percent=0.4,
        min_discount_for_notification=-5.0,
        steam_currency_id=1,
        currency_symbol="$",
        requests_per_proxy=12,
        proxy_cooldown=5.0,
        proxy_success_cooldown=0.3,
        min_request_delay=0.15,
        max_request_delay=0.5
    )
    
    print("=" * 80)
    print("🚀 ЗАПУСК ПАРСЕРА STEAM MARKET")
    print("=" * 80)
    print(f"💡 Уведомления при скидке >= {config.min_discount_for_notification}%")
    print(f"💡 Остановка парсинга оружия при цене > мин. × {config.high_price_multiplier}")
    print(f"💡 Парсятся оружия в диапазоне: ${config.min_weapon_price} - ${config.max_weapon_price}")
    print(f"💡 Макс. страниц на оружие: {config.max_pages_per_weapon}")
    print(f"💡 Циклический обход оружий: ВКЛЮЧЕН")
    print(f"💡 Циклическое использование прокси: ВКЛЮЧЕНО")
    print(f"💡 Проверка дублирования по Float: ВКЛЮЧЕНА")
    print(f"\n⏱ Задержки:")
    print(f"  • Между страницами: {config.page_delay}с")
    print(f"  • Между стикерами: {config.sticker_delay}с")
    print(f"  • Между оружиями: {config.weapon_delay}с")
    print("=" * 80)
    
    parser = ThreadSafeSteamStickerParser(config)
    
    if parser.weapon_pool:
        parser.run()
    else:
        print("❌ Нет оружий для парсинга")


if __name__ == "__main__":
    main()
