# steam_parser_new.py
import requests
import json
import time
import re
from typing import List, Dict, Optional, Tuple
from dataclasses import dataclass
from datetime import datetime
from urllib.parse import quote, urlencode
import threading
import os
import subprocess
import platform
import random
from collections import deque


@dataclass
class Config:
    page_delay: float = 4.0
    sticker_delay: float = 1.0
    weapon_delay: float = 4.0
    max_attempts: int = 3
    request_timeout: int = 25
    max_pages_per_weapon: int = 50
    max_items_to_process: int = 2000

    num_threads: int = 1
    use_proxies: bool = True

    proxies_file: str = "proxies.txt"
    stickers_cache_file: str = "stickers_cache.json"
    results_dir: str = "results"
    cookies_file: str = "steam_cookies.json"
    weapons_min_price_file: str = "weapons_min_price.json"
    groups_file: str = "cs2_G.json"

    min_weapon_price: float = 0.07
    max_weapon_price: float = 6.00

    high_price_multiplier: float = 10.0
    min_sticker_price_for_percent: float = 0.4
    min_discount_for_notification: float = 5.0

    steam_currency_id: int = 1

    # Фолбэк цены стикера через ISteamMarket/GetAssetPriceOverview (по market_hash_name),
    # если G-группа стикера не найдена в cs2_G.json (например, после обновлений рынка)
    priceoverview_fallback: bool = True

    min_request_delay: float = 3.0
    max_request_delay: float = 5.0

    requests_per_proxy: int = 12
    proxy_success_cooldown: float = 0.3
    proxy_failure_cooldown: float = 60.0
    proxy_max_failures: int = 3
    proxy_reactivate_after: float = 300.0


WEAR_MAP = {
    "Factory New": ("WearCategory0", 0),
    "Minimal Wear": ("WearCategory1", 1),
    "Field-Tested": ("WearCategory2", 2),
    "Well-Worn": ("WearCategory3", 3),
    "Battle-Scarred": ("WearCategory4", 4),
}

WEAR_RE = re.compile(
    r"\s*\((Factory New|Minimal Wear|Field-Tested|Well-Worn|Battle-Scarred)\)\s*$"
)


def split_market_hash_name(mhn: str) -> Tuple[str, Optional[str]]:
    m = WEAR_RE.search(mhn)
    wear = m.group(1) if m else None
    base = WEAR_RE.sub("", mhn).strip()
    if base.startswith("★ StatTrak™ "):
        base = base[len("★ StatTrak™ "):]
    elif base.startswith("★ "):
        base = base[2:]
    elif base.startswith("StatTrak™ "):
        base = base[len("StatTrak™ "):]
    elif base.startswith("Souvenir "):
        base = base[len("Souvenir "):]
    return base.strip(), wear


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
    def __init__(self, proxies: List[str], config: Config):
        self.config = config
        self.proxies = []
        self.proxy_index = 0
        self.lock = threading.Lock()

        for proxy_str in proxies:
            proxy_str = proxy_str.strip()
            if not proxy_str:
                continue
            parsed = self._parse_proxy(proxy_str)
            if parsed:
                self.proxies.append(parsed)

        print(f"✅ Прокси-менеджер: загружено {len(self.proxies)} из {len(proxies)}")

    @staticmethod
    def _parse_proxy(proxy_str: str) -> Optional[Dict]:
        try:
            if '@' in proxy_str:
                auth_part, host_part = proxy_str.rsplit('@', 1)
                if ':' not in auth_part or ':' not in host_part:
                    return None
                username, password = auth_part.split(':', 1)
                host, port = host_part.split(':', 1)
                url = f"http://{quote(username, safe='')}:{quote(password, safe='')}@{host}:{port}"
                return {
                    'host': host, 'port': port, 'url': url,
                    'requests_count': 0, 'is_active': True, 'failures': 0,
                    'cooldown_until': 0, 'last_used': 0, 'total_requests': 0,
                }
            elif ':' in proxy_str:
                host, port = proxy_str.split(':', 1)
                return {
                    'host': host, 'port': port, 'url': f"http://{host}:{port}",
                    'requests_count': 0, 'is_active': True, 'failures': 0,
                    'cooldown_until': 0, 'last_used': 0, 'total_requests': 0,
                }
        except Exception:
            pass
        return None

    def get_proxy(self) -> Optional[Dict]:
        if not self.proxies:
            return None
        with self.lock:
            now = time.time()
            active = [p for p in self.proxies if p['is_active']]
            if not active:
                for p in self.proxies:
                    if now - p['last_used'] > self.config.proxy_reactivate_after:
                        p['is_active'] = True
                        p['failures'] = 0
                        p['cooldown_until'] = 0
                        p['requests_count'] = 0
                active = [p for p in self.proxies if p['is_active']]
                if not active:
                    return None

            available = [
                p for p in active
                if now >= p['cooldown_until'] and p['requests_count'] < self.config.requests_per_proxy
            ]
            if not available:
                for p in active:
                    p['requests_count'] = 0
                available = [p for p in active if now >= p['cooldown_until']] or active

            if not available:
                return None

            start = self.proxy_index % len(available)
            for i in range(len(available)):
                p = available[(start + i) % len(available)]
                if p['is_active'] and now >= p['cooldown_until']:
                    p['requests_count'] += 1
                    p['total_requests'] += 1
                    p['last_used'] = now
                    self.proxy_index += 1
                    return p
            return None

    def mark_success(self, proxy: Dict):
        with self.lock:
            proxy['failures'] = 0
            proxy['cooldown_until'] = time.time() + self.config.proxy_success_cooldown

    def mark_failure(self, proxy: Dict):
        with self.lock:
            proxy['failures'] += 1
            if proxy['failures'] >= self.config.proxy_max_failures:
                proxy['is_active'] = False
                print(f"❌ Прокси {proxy['host']}:{proxy['port']} отключен")
            else:
                proxy['cooldown_until'] = time.time() + self.config.proxy_failure_cooldown

    def get_stats(self) -> Dict:
        with self.lock:
            active = sum(1 for p in self.proxies if p['is_active'])
            total_requests = sum(p['total_requests'] for p in self.proxies)
            return {'total': len(self.proxies), 'active': active, 'total_requests': total_requests}


class SteamCookieManager:
    # Заголовки как у Chrome при queryAction
    BROWSER_HEADERS = {
        "accept": "*/*",
        "accept-language": "ru-RU,ru;q=0.9,en-US;q=0.8,en;q=0.7",
        "sec-ch-ua": '"Google Chrome";v="149", "Chromium";v="149", "Not)A;Brand";v="24"',
        "sec-ch-ua-mobile": "?0",
        "sec-ch-ua-platform": '"macOS"',
        "sec-fetch-dest": "empty",
        "sec-fetch-mode": "cors",
        "sec-fetch-site": "same-origin",
        "x-valve-request-type": "queryAction",
        "User-Agent": (
            "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
            "AppleWebKit/537.36 (KHTML, like Gecko) "
            "Chrome/149.0.0.0 Safari/537.36"
        ),
    }
    BROWSER_COOKIES = {
        "bMarketOptOut": "1",
        "steamCurrencyId": "1",
        "Steam_Language": "english",
        "timezoneOffset": "10800,0",
        "timezoneName": "Europe/Moscow",
    }

    def __init__(self, cookies_file: str):
        self.cookies_file = cookies_file

    def apply(self, session: requests.Session):
        session.headers.update(self.BROWSER_HEADERS)
        for k, v in self.BROWSER_COOKIES.items():
            session.cookies.set(k, v, domain=".steamcommunity.com", path="/")
        if os.path.exists(self.cookies_file):
            try:
                with open(self.cookies_file, "r", encoding="utf-8") as f:
                    data = json.load(f)
                for c in data:
                    if "name" in c and "value" in c:
                        session.cookies.set(
                            c["name"], c["value"],
                            domain=c.get("domain", ".steamcommunity.com"),
                            path=c.get("path", "/"),
                        )
            except Exception as e:
                print(f"⚠️ Ошибка загрузки cookies: {e}")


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
            elif self.system == "Linux":
                subprocess.run(["notify-send", title, message], capture_output=True)
            else:
                print(f"\n🔔 {title} - {message}")
        except Exception:
            pass

    def send_item_notification(self, weapon: StickerWeapon, config: Config):
        if weapon.discount_percent >= config.min_discount_for_notification:
            self.send_notification(
                "🎯 НОВЫЙ ПРЕДМЕТ!",
                f"{weapon.weapon_name} | Скидка: {weapon.discount_percent}%",
                f"Цена: {weapon.weapon_price} | Оценка: ${weapon.total_calculated_price:,.2f}",
            )


class FoundItemsTracker:
    def __init__(self, file_path: str):
        self.file_path = file_path
        self.found_items = {}
        self.lock = threading.Lock()
        self.load_from_file()

    @staticmethod
    def _key(weapon_name: str, float_value: Optional[float]) -> str:
        return f"{weapon_name}|{float_value:.12f}" if float_value is not None else f"{weapon_name}|nofloat"

    def load_from_file(self):
        if not os.path.exists(self.file_path):
            return
        try:
            with open(self.file_path, "r", encoding="utf-8") as f:
                content = f.read()
            blocks = re.findall(r"={80}\n\[НАЙДЕН\] (.*?)\n-{80}\n", content, re.DOTALL)
            for block in blocks:
                wm = re.search(r"Оружие: (.+)", block)
                fm = re.search(r"Float:\s*([\d.]+)", block)
                if wm:
                    fv = float(fm.group(1)) if fm else None
                    self.found_items[self._key(wm.group(1).strip(), fv)] = True
        except Exception as e:
            print(f"⚠️ Ошибка загрузки найденных: {e}")

    def is_duplicate(self, weapon_name: str, float_value: Optional[float]) -> bool:
        with self.lock:
            return self._key(weapon_name, float_value) in self.found_items

    def add_item(self, weapon_name: str, float_value: Optional[float]):
        with self.lock:
            self.found_items[self._key(weapon_name, float_value)] = True


class ThreadSafeSteamStickerParser:
    def __init__(self, config: Config):
        self.config = config
        self.cookie_manager = SteamCookieManager(self.config.cookies_file)
        self.system_notifier = SystemNotifier()

        self.weapons_min_price_db = self.load_weapons_min_price_db()
        self.groups = self.load_groups()
        # Обратная карта: G-id -> market_hash_name (для фолбэка цен по новым стикерам)
        self.groups_by_gid = {v: k for k, v in self.groups.items()}

        if not self.weapons_min_price_db:
            print("❌ weapons_min_price.json пуст или не найден")
            return
        if not self.groups:
            print("❌ cs2_G.json пуст или не найден")
            return

        self.weapon_pool = deque()
        skipped_no_group = 0
        skipped_no_wear = 0
        for mhn, price in self.weapons_min_price_db.items():
            if not (self.config.min_weapon_price <= price <= self.config.max_weapon_price):
                continue
            base, wear = split_market_hash_name(mhn)
            gid = self.groups.get(base)
            if not gid:
                skipped_no_group += 1
                continue
            if not wear or wear not in WEAR_MAP:
                skipped_no_wear += 1
                continue
            wear_cat, wear_idx = WEAR_MAP[wear]
            self.weapon_pool.append({
                "mhn": mhn, "base": base, "wear": wear,
                "wear_cat": wear_cat, "wear_idx": wear_idx,
                "gid": gid, "min_price": price,
                "is_stattrak": "StatTrak™" in mhn,
            })

        if skipped_no_group:
            print(f"⚠️ Пропущено {skipped_no_group} предметов: нет G... ID в cs2_G.json")
        if skipped_no_wear:
            print(f"⚠️ Пропущено {skipped_no_wear} предметов: нет износа в имени")

        if not self.weapon_pool:
            print("❌ Нет предметов для парсинга")
            return

        self.stickers_cache = self.load_stickers_cache()
        self.stickers_cache_lock = threading.Lock()
        self.stickers_cache_dirty = False
        self.last_cache_save_time = time.time()

        self.thread_sessions: Dict[int, Dict] = {}
        self.thread_sessions_lock = threading.Lock()

        self.sticker_weapons = []
        self.sticker_weapons_lock = threading.Lock()

        self.total_items_found = 0
        self.total_items_found_lock = threading.Lock()

        self.stop_parsing = False
        self.pool_lock = threading.Lock()

        if not os.path.exists(self.config.results_dir):
            os.makedirs(self.config.results_dir)

        self.found_items_file = os.path.join(self.config.results_dir, "found_items.txt")
        self.found_tracker = FoundItemsTracker(self.found_items_file)

        if not os.path.exists(self.found_items_file):
            with open(self.found_items_file, "w", encoding="utf-8") as f:
                f.write("=" * 80 + "\n")
                f.write(f"НАЙДЕННЫЕ ПРЕДМЕТЫ СО СКИДКОЙ ≥ {self.config.min_discount_for_notification}%\n")
                f.write(f"Создан: {datetime.now().strftime('%Y-%m-%d %H:%M:%S')}\n")
                f.write("=" * 80 + "\n\n")

        self.start_cache_saver()

        self.proxy_manager = None
        if self.config.use_proxies:
            proxies = self.load_proxies_from_file()
            print(f"📄 {self.config.proxies_file}: найдено {len(proxies)} строк")
            if proxies:
                self.proxy_manager = ProxyManager(proxies, self.config)
            else:
                print("⚠️ use_proxies=True, но proxies.txt пуст — работаем БЕЗ прокси")

        print(f"\n📊 Инициализация:")
        print(f"  • Оружий в пуле: {len(self.weapon_pool)}")
        print(f"  • Потоков: {self.config.num_threads}")
        print(f"  • Прокси: {'ВКЛ' if self.proxy_manager else 'ВЫКЛ'}")
        print(f"  • Диапазон цен: ${self.config.min_weapon_price} - ${self.config.max_weapon_price}")
        print(f"  • Мин. скидка: {self.config.min_discount_for_notification}%")
        print(f"  • Мин. цена стикера для %: ${self.config.min_sticker_price_for_percent}")
        print(f"  • Множитель остановки: {self.config.high_price_multiplier}x")

    def load_weapons_min_price_db(self) -> Dict[str, float]:
        db = {}
        try:
            with open(self.config.weapons_min_price_file, "r", encoding="utf-8") as f:
                data = json.load(f)
            for name, pd in data.items():
                if isinstance(pd, dict):
                    p = pd.get("numeric_price", 0)
                    if p and p > 0:
                        db[name] = float(p)
                elif isinstance(pd, (int, float)):
                    db[name] = float(pd)
            print(f"✅ weapons_min_price.json: {len(db)} записей")
        except Exception as e:
            print(f"❌ Ошибка weapons_min_price.json: {e}")
        return db

    def load_groups(self) -> Dict[str, str]:
        try:
            with open(self.config.groups_file, "r", encoding="utf-8") as f:
                data = json.load(f)
            print(f"✅ cs2_G.json: {len(data)} групп")
            return data
        except Exception as e:
            print(f"❌ Ошибка cs2_G.json: {e}")
            return {}

    def load_stickers_cache(self) -> Dict[str, Tuple[str, float]]:
        cache = {}
        try:
            if os.path.exists(self.config.stickers_cache_file):
                with open(self.config.stickers_cache_file, "r", encoding="utf-8") as f:
                    data = json.load(f)
                for k, v in data.items():
                    cache[k] = (v["original_price"], v["numeric_price"])
                print(f"✅ stickers_cache.json: {len(cache)} стикеров")
        except Exception as e:
            print(f"⚠️ Ошибка stickers_cache: {e}")
        return cache

    def _save_stickers_cache_unsafe(self):
        try:
            existing = {}
            if os.path.exists(self.config.stickers_cache_file):
                try:
                    with open(self.config.stickers_cache_file, "r", encoding="utf-8") as f:
                        existing = json.load(f)
                except Exception:
                    existing = {}
            for name, (op, np_) in self.stickers_cache.items():
                existing[name] = {
                    "original_price": op,
                    "numeric_price": np_,
                    "last_updated": datetime.now().isoformat(),
                }
            with open(self.config.stickers_cache_file, "w", encoding="utf-8") as f:
                json.dump(existing, f, indent=2, ensure_ascii=False)
        except Exception as e:
            print(f"⚠️ Ошибка сохранения кэша: {e}")

    def save_stickers_cache(self):
        with self.stickers_cache_lock:
            self._save_stickers_cache_unsafe()
            self.stickers_cache_dirty = False
            self.last_cache_save_time = time.time()

    def start_cache_saver(self):
        def loop():
            while True:
                time.sleep(30)
                try:
                    with self.stickers_cache_lock:
                        if self.stickers_cache_dirty:
                            self._save_stickers_cache_unsafe()
                            self.stickers_cache_dirty = False
                            self.last_cache_save_time = time.time()
                except Exception:
                    pass
        threading.Thread(target=loop, daemon=True).start()

    def load_proxies_from_file(self) -> List[str]:
        try:
            if not os.path.exists(self.config.proxies_file):
                print(f"⚠️ Файл {self.config.proxies_file} не найден")
                return []
            with open(self.config.proxies_file, "r", encoding="utf-8-sig") as f:
                lines = [l.strip() for l in f if l.strip() and not l.startswith('#')]
            return lines
        except Exception as e:
            print(f"❌ Ошибка загрузки прокси: {e}")
            return []

    def _create_session(self, proxy: Optional[Dict]) -> requests.Session:
        s = requests.Session()
        self.cookie_manager.apply(s)
        if proxy:
            s.proxies.update({'http': proxy['url'], 'https': proxy['url']})
        return s

    def _get_thread_session(self, thread_id: int, proxy: Optional[Dict]) -> requests.Session:
        proxy_key = f"{proxy['host']}:{proxy['port']}" if proxy else "direct"
        with self.thread_sessions_lock:
            entry = self.thread_sessions.get(thread_id)
            if entry is None or entry['proxy_key'] != proxy_key:
                if entry:
                    entry['session'].close()
                self.thread_sessions[thread_id] = {
                    'session': self._create_session(proxy),
                    'proxy_key': proxy_key,
                }
            return self.thread_sessions[thread_id]['session']

    def make_request(self, url: str, thread_id: int, referer: str = "") -> Optional[requests.Response]:
        time.sleep(random.uniform(self.config.min_request_delay, self.config.max_request_delay))

        for attempt in range(self.config.max_attempts):
            proxy = None
            if self.proxy_manager:
                proxy = self.proxy_manager.get_proxy()
                if not proxy:
                    print("  ⚠️ Нет доступных прокси, пауза 5с")
                    time.sleep(5)
                    continue

            session = self._get_thread_session(thread_id, proxy)
            # Referer как в Chrome — под конкретную страницу
            if referer:
                session.headers["Referer"] = referer

            proxy_label = f"{proxy['host']}:{proxy['port']}" if proxy else "DIRECT"

            try:
                r = session.get(url, timeout=self.config.request_timeout)

                if r.status_code == 200:
                    if self.proxy_manager and proxy:
                        self.proxy_manager.mark_success(proxy)
                    return r

                if r.status_code == 429:
                    print(f"  🚫 429 через {proxy_label}, пауза 5 мин...")
                    if self.proxy_manager and proxy:
                        self.proxy_manager.mark_failure(proxy)
                    with self.thread_sessions_lock:
                        entry = self.thread_sessions.pop(thread_id, None)
                        if entry:
                            entry['session'].close()
                    time.sleep(300)
                    continue

                if r.status_code == 403:
                    print(f"  🚫 403 через {proxy_label}")
                    if self.proxy_manager and proxy:
                        self.proxy_manager.mark_failure(proxy)
                    with self.thread_sessions_lock:
                        entry = self.thread_sessions.pop(thread_id, None)
                        if entry:
                            entry['session'].close()
                    continue

                print(f"  🚫 HTTP {r.status_code} через {proxy_label}")
                if self.proxy_manager and proxy:
                    self.proxy_manager.mark_failure(proxy)
                time.sleep(3)

            except requests.exceptions.RequestException as e:
                print(f"  ⚠️ {type(e).__name__} через {proxy_label}: {e}")
                if self.proxy_manager and proxy:
                    self.proxy_manager.mark_failure(proxy)
                with self.thread_sessions_lock:
                    entry = self.thread_sessions.pop(thread_id, None)
                    if entry:
                        entry['session'].close()
                time.sleep(3)

        return None

    def build_listings_url(self, gid: str, start: int, wear_cat: Optional[str] = None) -> str:
        filters = {}
        if wear_cat:
            filters["Exterior"] = [wear_cat]
        qp = [{
            "appid": 730,
            "strItemName": gid,
            "filters": filters,
            "accessoryFilters": {"accessory_CSGO_Tool_Sticker": ["$any$"]},
            "propertyFilters": {},
            "start": start,
        }]
        return (
            "https://steamcommunity.com/market/actions?q=QueryListingsForItem&qp="
            + quote(json.dumps(qp, separators=(",", ":")), safe="")
        )

    def build_listing_page_url(self, gid: str, wear_cat: Optional[str]) -> str:
        params = {"appid": "730"}
        if wear_cat:
            params["category_Exterior"] = wear_cat
        return f"https://steamcommunity.com/market/listings/730/{gid}?{urlencode(params)}"

    def _sticker_price_by_name(self, sticker_mhn: str, thread_id: int) -> Tuple[str, float]:
        with self.stickers_cache_lock:
            if sticker_mhn in self.stickers_cache:
                return self.stickers_cache[sticker_mhn]

        gid = self.groups.get(sticker_mhn)
        if not gid:
            base, _ = split_market_hash_name(sticker_mhn)
            gid = self.groups.get(base)

        price = 0.0
        if gid:
            url = self.build_listings_url(gid, start=0)
            referer = self.build_listing_page_url(gid, None)
            r = self.make_request(url, thread_id, referer=referer)
            if r:
                try:
                    data = r.json().get("data") or {}
                    listings = data.get("listings", [])
                    if listings:
                        cheapest = min(listings, key=lambda l: l.get("unPrice", 0) + l.get("unFee", 0))
                        price = (cheapest.get("unPrice", 0) + cheapest.get("unFee", 0)) / 100.0
                except Exception:
                    pass
        else:
            # Стикеры из свежих обновлений могут отсутствовать в cs2_G.json —
            # фолбэк через ISteamMarket/GetAssetPriceOverview по market_hash_name
            if self.config.priceoverview_fallback:
                price = self._sticker_price_by_overview(sticker_mhn, thread_id)

        orig = f"$ {price:,.2f}" if price > 0 else "$ 0"
        with self.stickers_cache_lock:
            self.stickers_cache[sticker_mhn] = (orig, price)
            self.stickers_cache_dirty = True
        time.sleep(self.config.sticker_delay)
        return orig, price

    def _sticker_price_by_overview(self, mhn: str, thread_id: int) -> float:
        # Прямой запрос к стандартному endpoint /market/priceoverview/ —
        # GetAssetPriceOverview через /market/actions не работает для стикеров
        try:
            params = {"appid": 730, "currency": self.config.steam_currency_id,
                      "market_hash_name": mhn}
            url = "https://steamcommunity.com/market/priceoverview/?" + urlencode(params)
            referer = f"https://steamcommunity.com/market/listings/730/{quote(mhn, safe='')}"
            r = self.make_request(url, thread_id, referer=referer)
            if not r:
                return 0.0
            data = r.json()
            if not data.get("success"):
                return 0.0
            # lowest_price приходит как строка вида "$ 12.34" — парсим число
            for key in ("lowest_price", "median_price"):
                p = data.get(key)
                if isinstance(p, str):
                    cleaned = re.sub(r"[^\d.,]", "", p).replace(",", "")
                    # если была десятичная запятая — приводим к точке
                    cleaned = re.sub(r"[^\d.]", "", cleaned.replace(",", ".")) \
                        if cleaned.count(",") == 1 and "." not in cleaned else cleaned
                    try:
                        val = float(cleaned) if cleaned else 0.0
                    except ValueError:
                        val = 0.0
                    if val > 0:
                        return val
                elif isinstance(p, (int, float)) and p > 0:
                    return p / 100.0
        except Exception:
            pass
        return 0.0

    def resolve_sticker_prices(self, sticker_mhns: List[str], thread_id: int):
        counts = {}
        for s in sticker_mhns:
            counts[s] = counts.get(s, 0) + 1

        origs, nums, pcts, percents = [], [], [], []
        for s in sticker_mhns:
            orig, num = self._sticker_price_by_name(s, thread_id)
            if num >= self.config.min_sticker_price_for_percent:
                c = counts.get(s, 1)
                perc = 10 if c == 1 else 15 if c == 2 else 20
                pct = round(num * (perc / 100), 9)
            else:
                perc = 0
                pct = 0.0
            origs.append(orig)
            nums.append(num)
            pcts.append(pct)
            percents.append(perc)
        return origs, nums, pcts, percents

    def build_market_url(self, gid: str, wear_cat: Optional[str], listing_id: str) -> str:
        params = {"accessory_CSGO_Tool_Sticker": "$any$", "appid": "730", "detail": listing_id}
        if wear_cat:
            params["category_Exterior"] = wear_cat
        return f"https://steamcommunity.com/market/listings/730/{gid}?{urlencode(params)}"

    def parse_listing(self, listing: dict, weapon_info: dict, page_num: int, pos: int, thread_id: int) -> Optional[StickerWeapon]:
        desc = listing.get("description", {})
        asset = listing.get("asset", {})

        price = (listing.get("unPrice", 0) + listing.get("unFee", 0)) / 100.0
        if price <= 0:
            return None

        mhn = desc.get("market_hash_name", "")
        if not mhn or mhn != weapon_info["mhn"]:
            return None

        float_val = None
        pattern_id = None
        custom_name = None
        for p in asset.get("asset_properties", []):
            pid = p.get("propertyid")
            if pid == 2:
                float_val = p.get("float_value")
            elif pid == 1:
                pattern_id = p.get("int_value")
            elif pid == 5:
                custom_name = p.get("string_value")

        sticker_mhns = []
        for acc in asset.get("asset_accessories", []):
            ad = acc.get("description", {})
            name = ad.get("market_hash_name")
            if name:
                sticker_mhns.append(name)

        if not sticker_mhns:
            return None

        origs, nums, pcts, percents = self.resolve_sticker_prices(sticker_mhns, thread_id)

        total_pct = sum(pcts)
        total_calc = weapon_info["min_price"] + total_pct
        ratio = round((price / total_calc) * 100, 2) if total_calc > 0 else 0.0
        discount = round(100 - ratio, 2) if total_calc > 0 else 0.0

        url = self.build_market_url(weapon_info["gid"], weapon_info["wear_cat"], listing.get("listingid", ""))

        return StickerWeapon(
            asset_id=asset.get("id", ""),
            weapon_name=weapon_info["mhn"],
            weapon_price=f"$ {price:,.2f}",
            weapon_numeric_price=price,
            weapon_min_price=weapon_info["min_price"],
            float_value=float_val,
            stickers=sticker_mhns,
            sticker_prices=origs,
            sticker_numeric_prices=nums,
            sticker_percent_prices=pcts,
            sticker_percents=percents,
            pattern_id=pattern_id,
            custom_name=custom_name,
            page_number=page_num,
            item_position=pos,
            total_stickers_price=sum(nums),
            total_percent_price=total_pct,
            total_calculated_price=total_calc,
            price_ratio_percent=ratio,
            discount_percent=discount,
            steam_market_url=url,
            timestamp=datetime.now(),
            is_stattrak=weapon_info["is_stattrak"],
            thread_id=thread_id,
        )

    def save_found_item(self, w: StickerWeapon) -> bool:
        if w.discount_percent < self.config.min_discount_for_notification:
            return False
        if self.found_tracker.is_duplicate(w.weapon_name, w.float_value):
            return False
        self.found_tracker.add_item(w.weapon_name, w.float_value)

        try:
            with open(self.found_items_file, "a", encoding="utf-8") as f:
                f.write("=" * 80 + "\n")
                f.write(f"[НАЙДЕН] {w.timestamp.strftime('%Y-%m-%d %H:%M:%S')}\n")
                f.write(f"Тип: {'StatTrak™' if w.is_stattrak else 'Обычная'}\n")
                f.write(f"Оружие: {w.weapon_name}\n")
                f.write(f"Цена: {w.weapon_price}\n")
                f.write(f"Минимальная цена: ${w.weapon_min_price:,.2f}\n")
                f.write(f"Расчетная стоимость: ${w.total_calculated_price:,.2f}\n")
                f.write(f"Скидка: {w.discount_percent}%\n")
                if w.float_value is not None:
                    f.write(f"Float: {w.float_value:.12f}\n")
                else:
                    f.write("Float: Нет\n")
                if w.pattern_id:
                    f.write(f"Pattern ID: {w.pattern_id}\n")
                if w.custom_name:
                    f.write(f"Кастомное имя: {w.custom_name}\n")
                f.write("Стикеры:\n")
                for s, p, pp, pc in zip(w.stickers, w.sticker_prices, w.sticker_percent_prices, w.sticker_percents):
                    if pp > 0:
                        f.write(f"  - {s}: {p} ({pc}%: ${pp:.2f})\n")
                    else:
                        f.write(f"  - {s}: {p} (ниже порога)\n")
                f.write(f"Ссылка: {w.steam_market_url}\n")
                f.write("-" * 80 + "\n\n")
            self.system_notifier.send_item_notification(w, self.config)
            print(f"💾 СОХРАНЕН: {w.weapon_name} | ${w.weapon_numeric_price:.2f} | скидка {w.discount_percent}%")
            return True
        except Exception as e:
            print(f"⚠️ Ошибка сохранения: {e}")
            return False

    def parse_weapon(self, weapon_info: dict, thread_id: int) -> int:
        gid = weapon_info["gid"]
        mhn = weapon_info["mhn"]
        wear_cat = weapon_info["wear_cat"]
        min_price = weapon_info["min_price"]

        print(f"\n🔫 {mhn}  gid={gid}  wear={weapon_info['wear']} ({wear_cat})  min=${min_price:.2f}")

        start = 0
        page_num = 1
        found = 0
        processed = 0
        stop_reason = ""

        while page_num <= self.config.max_pages_per_weapon and not self.stop_parsing:
            if processed >= self.config.max_items_to_process:
                stop_reason = f"лимит {self.config.max_items_to_process}"
                break

            url = self.build_listings_url(gid, start, wear_cat)
            referer = self.build_listing_page_url(gid, wear_cat)
            r = self.make_request(url, thread_id, referer=referer)
            if not r:
                stop_reason = "нет ответа"
                break

            try:
                payload = r.json()
            except Exception:
                stop_reason = "bad json"
                print(f"  ⚠️ bad json: {r.text[:200]}")
                break

            data = payload.get("data")
            if data is None:
                print(f"  ℹ️ Нет листингов для {gid} (data: null)")
                stop_reason = "нет листингов"
                break

            listings = data.get("listings", [])
            total = data.get("total_count", 0)
            more = data.get("more", False)

            print(f"  📄 стр {page_num}: start={start}, получено {len(listings)}, total={total}, more={more}")

            if not listings:
                stop_reason = "пустая страница"
                break

            stop_by_price = False
            for lst in listings:
                if processed >= self.config.max_items_to_process:
                    stop_reason = f"лимит {self.config.max_items_to_process}"
                    stop_by_price = True
                    break
                processed += 1

                price = (lst.get("unPrice", 0) + lst.get("unFee", 0)) / 100.0
                if price > min_price * self.config.high_price_multiplier:
                    stop_reason = f"цена ${price:.2f} > мин ${min_price:.2f} × {self.config.high_price_multiplier}"
                    print(f"  ⏹ {stop_reason}")
                    stop_by_price = True
                    break

                w = self.parse_listing(lst, weapon_info, page_num, processed, thread_id)
                if w is None:
                    continue

                found += 1
                with self.sticker_weapons_lock:
                    self.sticker_weapons.append(w)
                if self.save_found_item(w):
                    with self.total_items_found_lock:
                        self.total_items_found += 1

            if stop_by_price:
                break

            if not more or start + len(listings) >= total:
                stop_reason = "конец списка"
                break

            start += len(listings)
            page_num += 1
            time.sleep(self.config.page_delay)

        print(f"  ✅ {mhn}: найдено {found}, причина: {stop_reason}")
        return found

    def run(self):
        print(f"\n🚀 Запуск. Потоков: {self.config.num_threads}")
        threads = []
        for i in range(self.config.num_threads):
            t = threading.Thread(target=self._worker, args=(i,), daemon=True)
            t.start()
            threads.append(t)

        try:
            for t in threads:
                t.join()
        except KeyboardInterrupt:
            print("\n⚠️ Остановка...")
            self.stop_parsing = True
            for t in threads:
                t.join(timeout=3)
            self.save_stickers_cache()
            print(f"\n📊 Найдено уникальных: {self.total_items_found}")
            print(f"📊 В кэше стикеров: {len(self.stickers_cache)}")
            if self.proxy_manager:
                s = self.proxy_manager.get_stats()
                print(f"📊 Прокси: {s['active']}/{s['total']} активны, запросов {s['total_requests']}")

    def _worker(self, thread_id: int):
        while not self.stop_parsing:
            with self.pool_lock:
                if not self.weapon_pool:
                    return
                info = self.weapon_pool.popleft()
                self.weapon_pool.append(info)
            self.parse_weapon(info, thread_id)
            time.sleep(self.config.weapon_delay)


def main():
    config = Config(
        page_delay=4.0,
        sticker_delay=1.0,
        weapon_delay=4.0,
        num_threads=1,
        use_proxies=True,
        min_weapon_price=0.07,
        max_weapon_price=6.00,
        min_sticker_price_for_percent=0.4,
        min_discount_for_notification=5.0,
        high_price_multiplier=10.0,
        max_pages_per_weapon=50,
        max_items_to_process=2000,
        request_timeout=25,
        max_attempts=3,
        min_request_delay=3.0,
        max_request_delay=5.0,
        groups_file="cs2_G.json",
        weapons_min_price_file="weapons_min_price.json",
        stickers_cache_file="stickers_cache.json",
        results_dir="results",
        cookies_file="steam_cookies.json",
        proxies_file="proxies.txt",
        requests_per_proxy=12,
        proxy_success_cooldown=0.3,
        proxy_failure_cooldown=60.0,
        proxy_max_failures=3,
        proxy_reactivate_after=300.0,
    )

    print("=" * 80)
    print("🚀 STEAM MARKET PARSER (Chrome-like headers)")
    print("=" * 80)

    parser = ThreadSafeSteamStickerParser(config)
    if not getattr(parser, "weapon_pool", None):
        print("❌ Нет оружий для парсинга")
        return
    parser.run()


if __name__ == "__main__":
    main()