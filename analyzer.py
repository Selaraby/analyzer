"""Competitor SEO Analyzer v2 — ملف واحد شامل.

- Crawl كامل للموقع (sitemap + robots.txt + BFS للروابط الداخلية)
- N-gram phrases (٢-٤ كلمات) بدل الكلمات المفردة
- Indexability per page + السبب التفصيلي
- Schema.org / JSON-LD detection
- Hreflang / i18n audit
- Page-type classifier + Quran topic matrix
- Trust & conversion elements + Performance deep
- Gap analysis + Markdown gap report لكل منافس
- PageSpeed Insights API (اختياري لو PAGESPEED_API_KEY متعينة)

Usage:
    python analyzer.py [--max-pages 80] [--delay 1.0]
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
import time
import xml.etree.ElementTree as ET
from collections import Counter, deque
from datetime import datetime
from pathlib import Path
from urllib.parse import urljoin, urlparse, urlunparse
from urllib.robotparser import RobotFileParser

import pandas as pd
import requests
import tldextract
from bs4 import BeautifulSoup

# ============================================================================
# CONFIG
# ============================================================================

USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/120.0 Safari/537.36 CompetitorSEOAnalyzer/2.0"
)
TIMEOUT = 25
DEFAULT_DELAY = 1.0
DEFAULT_MAX_PAGES = 80
DEFAULT_MAX_DEPTH = 4
PSI_ENDPOINT = "https://www.googleapis.com/pagespeedonline/v5/runPagespeed"

# ============================================================================
# STOPWORDS (English + Arabic) + REGEX
# ============================================================================

STOPWORDS_EN = {
    "the", "and", "for", "are", "but", "not", "you", "all", "can", "her", "was",
    "one", "our", "out", "his", "has", "have", "this", "that", "with", "from",
    "they", "will", "would", "what", "when", "your", "their", "there", "been",
    "were", "them", "than", "then", "into", "more", "some", "such", "only",
    "also", "about", "which", "these", "those", "other", "where", "after",
    "before", "while", "during", "is", "it", "in", "on", "at", "of", "to", "be",
    "by", "or", "as", "an", "if", "we", "us", "do", "so", "no", "up", "any",
    "may", "use", "via", "per", "etc", "should", "could", "very", "much", "most",
    "many", "well", "even", "just", "make", "made", "get", "got", "way", "ways",
    "i", "me", "my", "he", "she", "him", "its", "yet", "own",
}
STOPWORDS_AR = {
    "في", "من", "على", "إلى", "عن", "مع", "هذا", "هذه", "ذلك", "التي", "الذي",
    "الذين", "كان", "كانت", "هو", "هي", "هم", "نحن", "أنت", "أنا", "كل", "بعض",
    "غير", "حيث", "كما", "أو", "ثم", "قد", "لقد", "لم", "لا", "ما", "إن", "أن",
    "كي", "لكي", "حتى", "بعد", "قبل", "بين", "عند", "أيضا", "أيضًا", "ولكن",
    "لكن", "هناك", "هنا", "تلك", "هؤلاء", "أولئك", "إلا", "إذا", "إذ", "لو",
    "كذلك", "إلي", "علي", "الي", "ا", "و", "هل", "أم", "لن", "لي", "لك", "له",
    "بها", "بهم", "منها", "منهم", "كذا", "إنه", "إنها", "أي", "أيها", "أيتها",
}
STOPWORDS = STOPWORDS_EN | STOPWORDS_AR

WORD_RE = re.compile(r"[A-Za-z؀-ۿ][A-Za-z؀-ۿـ'\-]{1,}")
SENT_SPLIT_RE = re.compile(r"[.!?؟…\n\r\t،,;:\|\(\)\[\]\{\}<>«»\"'/\\]+")
PRICE_RE = re.compile(
    r"(\$\s*\d+|\d+\s*(usd|eur|gbp|sar|aed)\b|\d+\s*/\s*(month|mo|year|yr)\b"
    r"|\d+\s*\$|\d+\s*ج\.?|\d+\s*ريال|\d+\s*درهم|/\s*شهر|في\s*الشهر)",
    re.IGNORECASE,
)

# ============================================================================
# QURAN TOPIC MATRIX + PAGE-TYPE RULES
# ============================================================================

QURAN_TOPICS: dict[str, list[str]] = {
    "tajweed": ["tajweed", "tajwid", "tajwīd", "تجويد", "أحكام التلاوة"],
    "hifz_memorization": ["hifz", "hifdh", "memoriz", "memorise", "memorisation",
                          "تحفيظ", "حفظ القرآن", "حفظ"],
    "tafsir": ["tafsir", "tafseer", "tafsīr", "تفسير"],
    "arabic_language": ["learn arabic", "arabic language", "fusha", "fus-ha",
                        "اللغة العربية", "تعلم العربية", "العربية"],
    "ijazah": ["ijazah", "ijazaa", "ijazat", "ijaazah", "إجازة"],
    "kids": ["kids", "children", "for children", "child ", "for kids",
             "أطفال", "للأطفال", "طفل"],
    "women_female_teachers": ["female teacher", "female tutor", "sister teacher",
                              "women teacher", "ladies", "معلمة", "أخت",
                              "للنساء", "للأخوات"],
    "noorani_qaida": ["noorani", "nourania", "qa'ida", "qaida", "qaidah",
                      "قاعدة نورانية", "النورانية"],
    "qiraat_recitation": ["qira'at", "qiraat", "qiraah", "recitation", "تلاوة",
                          "قراءات", "القراءات العشر"],
    "free_trial_offer": ["free trial", "trial class", "free class",
                         "حصة مجانية", "تجربة مجانية"],
    "ramadan_seasonal": ["ramadan", "ramadhan", "رمضان"],
    "duas_supplications": ["dua", "duas", "supplication", "أدعية", "دعاء"],
    "fiqh_aqeedah": ["fiqh", "aqeedah", "aqidah", "islamic studies", "فقه",
                     "عقيدة"],
    "egyptian_teachers": ["egyptian teacher", "azhar", "al-azhar", "azhari",
                          "أزهر", "الأزهر"],
}

PAGE_TYPE_RULES: list[tuple[str, list[str], list[str]]] = [
    ("home", [r"^/?$", r"^/index", r"^/home"], []),
    ("pricing", [r"/pricing", r"/plans?", r"/fees?", r"/الاسعار",
                 r"/الأسعار", r"/اشتراك"],
     ["price", "month", "/mo", "/month", "package", "السعر", "الأسعار",
      "اشتراك", "/شهر"]),
    ("free_trial", [r"/free.?trial", r"/trial", r"/book.?(a.?)?trial",
                    r"/sign.?up", r"/register", r"/تسجيل"],
     ["free trial", "trial class", "book a trial", "تجربة مجانية",
      "حصة مجانية", "احجز تجربة"]),
    ("teachers", [r"/teachers?", r"/tutors?", r"/instructors?",
                  r"/معلم", r"/معلمين", r"/مدرس"],
     ["our teachers", "meet the team", "instructor", "tutor",
      "معلم", "مدرس", "معلمات"]),
    ("course", [r"/courses?", r"/programs?", r"/كورس", r"/برنامج",
                r"/الدورات"],
     ["course", "program", "curriculum", "دورة", "برنامج", "كورس"]),
    ("blog_post", [r"/blog/.+", r"/article/.+", r"/news/.+", r"/posts?/.+",
                   r"/المدونة/."], []),
    ("blog_index", [r"^/blog/?$", r"^/articles?/?$", r"^/news/?$",
                    r"^/posts?/?$"], []),
    ("faq", [r"/faq", r"/help", r"/الاسئلة", r"/الأسئلة"],
     ["frequently asked", "faq", "الأسئلة الشائعة"]),
    ("about", [r"/about", r"/who.we.are", r"/من.نحن"], []),
    ("contact", [r"/contact", r"/تواصل"],
     ["contact us", "تواصل معنا"]),
    ("testimonials", [r"/testimonial", r"/review", r"/آراء", r"/شهادات"],
     ["testimonial", "review", "rating", "آراء", "شهادات"]),
    ("login_register", [r"/login", r"/signin", r"/account", r"/dashboard"], []),
    ("legal", [r"/privacy", r"/terms", r"/cookie", r"/legal",
               r"/سياسة", r"/شروط"], []),
]

# ============================================================================
# URL HELPERS
# ============================================================================

def normalize_url(url: str) -> str:
    p = urlparse(url)
    return urlunparse((p.scheme.lower(), p.netloc.lower(),
                       p.path or "/", p.params, p.query, ""))


def registered_domain(url: str) -> str:
    e = tldextract.extract(url)
    return f"{e.domain}.{e.suffix}".lower()


def same_registered_domain(a: str, b: str) -> bool:
    return registered_domain(a) == registered_domain(b)


def safe_filename(s: str) -> str:
    return re.sub(r"[^A-Za-z0-9._-]", "_", s)[:80]


# ============================================================================
# ROBOTS.TXT + FETCH + SITEMAP
# ============================================================================

class RobotsChecker:
    def __init__(self, start_url: str):
        p = urlparse(start_url)
        self.robots_url = f"{p.scheme}://{p.netloc}/robots.txt"
        self.parser = RobotFileParser()
        self.parser.set_url(self.robots_url)
        self.available = False
        self.status_code: int | None = None
        self.sitemaps: list[str] = []
        self.raw = ""
        try:
            r = requests.get(self.robots_url,
                             headers={"User-Agent": USER_AGENT}, timeout=TIMEOUT)
            self.status_code = r.status_code
            if r.status_code == 200 and r.text.strip():
                self.raw = r.text
                self.parser.parse(r.text.splitlines())
                self.available = True
                for line in r.text.splitlines():
                    if line.lower().startswith("sitemap:"):
                        self.sitemaps.append(line.split(":", 1)[1].strip())
        except Exception:
            pass

    def can_fetch(self, url: str) -> bool:
        if not self.available:
            return True
        try:
            return self.parser.can_fetch(USER_AGENT, url)
        except Exception:
            return True


def fetch(url: str) -> tuple[requests.Response, float, int]:
    t0 = time.perf_counter()
    r = requests.get(url,
                     headers={"User-Agent": USER_AGENT,
                              "Accept-Language": "en,ar;q=0.9"},
                     timeout=TIMEOUT, allow_redirects=True)
    elapsed_ms = (time.perf_counter() - t0) * 1000
    r.encoding = r.apparent_encoding or r.encoding
    return r, elapsed_ms, len(r.content)


def _parse_sitemap_xml(content: bytes) -> tuple[str, list, list]:
    root = ET.fromstring(content)
    tag = root.tag.split("}")[-1] if "}" in root.tag else root.tag
    ns_uri = root.tag.split("}")[0][1:] if "}" in root.tag else ""
    ns = f"{{{ns_uri}}}" if ns_uri else ""
    if tag == "sitemapindex":
        children = []
        for sm in root.findall(f"{ns}sitemap"):
            loc = sm.find(f"{ns}loc")
            if loc is not None and loc.text:
                children.append(loc.text.strip())
        return "index", children, []
    if tag == "urlset":
        entries = []
        for u in root.findall(f"{ns}url"):
            loc = u.find(f"{ns}loc")
            lastmod = u.find(f"{ns}lastmod")
            if loc is not None and loc.text:
                entries.append({
                    "url": loc.text.strip(),
                    "lastmod": (lastmod.text.strip()
                                if lastmod is not None and lastmod.text else ""),
                })
        return "urlset", [], entries
    return "unknown", [], []


def fetch_sitemap(url: str, depth: int = 0, _seen=None) -> list[dict]:
    if _seen is None:
        _seen = set()
    if url in _seen or depth > 3:
        return []
    _seen.add(url)
    try:
        r = requests.get(url, headers={"User-Agent": USER_AGENT}, timeout=TIMEOUT)
        if r.status_code != 200:
            return []
        kind, children, urls = _parse_sitemap_xml(r.content)
        if kind == "index":
            out = []
            for c in children:
                out.extend(fetch_sitemap(c, depth + 1, _seen))
            return out
        return urls
    except Exception:
        return []


def discover_sitemap_entries(start_url: str,
                             robots: RobotsChecker) -> list[dict]:
    p = urlparse(start_url)
    candidates = list(robots.sitemaps) or [
        f"{p.scheme}://{p.netloc}/sitemap.xml",
        f"{p.scheme}://{p.netloc}/sitemap_index.xml",
        f"{p.scheme}://{p.netloc}/sitemap-index.xml",
    ]
    seen_urls = set()
    entries = []
    for sm in candidates:
        for e in fetch_sitemap(sm):
            if e["url"] not in seen_urls:
                seen_urls.add(e["url"])
                entries.append(e)
        if entries and sm in robots.sitemaps:
            break
    return entries


# ============================================================================
# CRAWLER (BFS)
# ============================================================================

def crawl(start_url: str, max_pages: int, max_depth: int, delay: float,
          progress=print) -> dict:
    robots = RobotsChecker(start_url)
    sitemap_entries = discover_sitemap_entries(start_url, robots)
    sitemap_url_set = {normalize_url(e["url"]) for e in sitemap_entries}

    queue: deque = deque()
    visited: set[str] = set()
    pages: list[dict] = []
    errors: list[dict] = []
    inbound_links: dict[str, set[str]] = {}

    start_norm = normalize_url(start_url)
    queue.append((start_norm, 0, "seed"))
    visited.add(start_norm)

    for entry in sitemap_entries:
        if not same_registered_domain(entry["url"], start_url):
            continue
        n = normalize_url(entry["url"])
        if n not in visited:
            visited.add(n)
            queue.append((n, 0, "sitemap"))
        if len(visited) >= max_pages * 3:
            break

    while queue and len(pages) < max_pages:
        url, depth, via = queue.popleft()
        if not robots.can_fetch(url):
            errors.append({"url": url, "error": "blocked_by_robots", "via": via})
            continue
        progress(f"    [{len(pages)+1}/{max_pages}] d={depth} ({via}) {url}")
        try:
            r, load_ms, size = fetch(url)
            soup = BeautifulSoup(r.text, "lxml")
            final_url_norm = normalize_url(r.url)
            pages.append({
                "url": url, "final_url": r.url,
                "final_url_norm": final_url_norm,
                "soup": soup, "html": r.text,
                "response_headers": dict(r.headers),
                "status_code": r.status_code,
                "load_ms": load_ms, "size_bytes": size,
                "depth": depth, "discovered_via": via,
                "from_sitemap": (url in sitemap_url_set
                                 or final_url_norm in sitemap_url_set),
            })
            if depth < max_depth and r.status_code == 200:
                for a in soup.find_all("a", href=True):
                    href = a["href"].strip()
                    if not href or href.startswith(
                        ("#", "javascript:", "mailto:", "tel:")):
                        continue
                    try:
                        absolute = normalize_url(urljoin(r.url, href))
                    except Exception:
                        continue
                    if not same_registered_domain(absolute, start_url):
                        continue
                    inbound_links.setdefault(absolute, set()).add(final_url_norm)
                    if absolute not in visited:
                        visited.add(absolute)
                        queue.append((absolute, depth + 1, "crawled"))
        except Exception as e:
            errors.append({"url": url, "error": f"{type(e).__name__}: {e}",
                           "via": via})
        time.sleep(delay)

    return {
        "start_url": start_url,
        "domain": registered_domain(start_url),
        "robots": robots,
        "sitemap_entries": sitemap_entries,
        "pages": pages,
        "errors": errors,
        "inbound_links": {k: list(v) for k, v in inbound_links.items()},
    }


# ============================================================================
# EXTRACTORS
# ============================================================================

def extract_meta(soup: BeautifulSoup) -> dict:
    def meta_val(name=None, prop=None):
        if name:
            tag = soup.find("meta",
                            attrs={"name": re.compile(f"^{name}$", re.I)})
        else:
            tag = soup.find("meta", attrs={"property": prop})
        return tag.get("content", "").strip() if tag else ""

    title_tag = soup.find("title")
    title = title_tag.get_text(strip=True) if title_tag else ""
    canonical_tag = soup.find("link", attrs={"rel": "canonical"})
    canonical = canonical_tag.get("href", "").strip() if canonical_tag else ""
    html_tag = soup.find("html")
    lang = html_tag.get("lang", "").strip() if html_tag else ""
    cs_tag = soup.find("meta", attrs={"charset": True})
    charset = cs_tag.get("charset", "") if cs_tag else ""
    return {
        "title": title, "title_length": len(title),
        "meta_description": meta_val(name="description"),
        "meta_keywords": meta_val(name="keywords"),
        "meta_robots": meta_val(name="robots"),
        "viewport": meta_val(name="viewport"),
        "canonical": canonical, "lang": lang, "charset": charset,
        "og_title": meta_val(prop="og:title"),
        "og_description": meta_val(prop="og:description"),
        "og_image": meta_val(prop="og:image"),
        "og_type": meta_val(prop="og:type"),
        "og_locale": meta_val(prop="og:locale"),
        "twitter_card": meta_val(name="twitter:card"),
    }


def extract_headings(soup: BeautifulSoup) -> dict:
    headings, counts = {}, {}
    for level in range(1, 7):
        tags = soup.find_all(f"h{level}")
        texts = [t.get_text(" ", strip=True) for t in tags
                 if t.get_text(strip=True)]
        headings[f"h{level}"] = texts
        counts[f"h{level}_count"] = len(texts)
    counts["total_headings"] = sum(counts.values())
    return {"headings": headings, "counts": counts}


def extract_links(soup: BeautifulSoup, base_url: str) -> dict:
    base_e = tldextract.extract(base_url)
    base_domain = f"{base_e.domain}.{base_e.suffix}".lower()
    internal, external, nofollow, anchor_texts = [], [], [], []
    for a in soup.find_all("a", href=True):
        href = a["href"].strip()
        if not href or href.startswith(("#", "javascript:", "mailto:", "tel:")):
            continue
        absolute = urljoin(base_url, href)
        parsed = urlparse(absolute)
        if not parsed.netloc:
            continue
        e = tldextract.extract(absolute)
        link_domain = f"{e.domain}.{e.suffix}".lower()
        rel = " ".join(a.get("rel", [])).lower()
        anchor = a.get_text(" ", strip=True)
        if "nofollow" in rel:
            nofollow.append(absolute)
        if link_domain == base_domain:
            internal.append(absolute)
            if anchor:
                anchor_texts.append(anchor)
        else:
            external.append(absolute)
    return {"internal": internal, "external": external, "nofollow": nofollow,
            "internal_count": len(internal), "external_count": len(external),
            "nofollow_count": len(nofollow), "anchor_texts": anchor_texts}


def _walk_schema_types(obj, out: list[str]) -> None:
    if isinstance(obj, dict):
        t = obj.get("@type")
        if isinstance(t, str):
            out.append(t)
        elif isinstance(t, list):
            out.extend([x for x in t if isinstance(x, str)])
        for v in obj.values():
            _walk_schema_types(v, out)
    elif isinstance(obj, list):
        for v in obj:
            _walk_schema_types(v, out)


def extract_schema(soup: BeautifulSoup) -> dict:
    types: list[str] = []
    blocks = 0
    for s in soup.find_all("script", attrs={"type": "application/ld+json"}):
        txt = s.string or s.get_text()
        if not txt:
            continue
        try:
            data = json.loads(txt)
        except Exception:
            cleaned = re.sub(r",\s*([}\]])", r"\1", txt.strip())
            try:
                data = json.loads(cleaned)
            except Exception:
                continue
        _walk_schema_types(data, types)
        blocks += 1
    microdata = [el.get("itemtype", "").split("/")[-1]
                 for el in soup.find_all(attrs={"itemtype": True})]
    microdata = [t for t in microdata if t]
    return {
        "json_ld_types": sorted(set(types)),
        "microdata_types": sorted(set(microdata)),
        "all_types": sorted(set(types + microdata)),
        "blocks_count": blocks,
    }


def extract_hreflang(soup: BeautifulSoup) -> dict:
    entries = []
    for link in soup.find_all("link",
                              attrs={"rel": "alternate", "hreflang": True}):
        entries.append({"hreflang": link.get("hreflang", "").strip(),
                        "href": link.get("href", "").strip()})
    langs = sorted({e["hreflang"] for e in entries if e["hreflang"]})
    return {"entries": entries, "languages": langs, "count": len(entries)}


def _tokenize(text: str) -> list[list[str]]:
    sentences = SENT_SPLIT_RE.split(text.lower())
    return [WORD_RE.findall(s) for s in sentences if WORD_RE.findall(s)]


def extract_ngrams(soup: BeautifulSoup, n_range=(2, 4), top_n=50) -> dict:
    soup_copy = BeautifulSoup(str(soup), "lxml")
    for t in soup_copy(["script", "style", "noscript"]):
        t.decompose()
    text = soup_copy.get_text(" ", strip=True)
    sentences = _tokenize(text)

    word_counter: Counter = Counter()
    ngram_counters = {n: Counter() for n in range(n_range[0], n_range[1] + 1)}

    for sent_tokens in sentences:
        for tok in sent_tokens:
            if len(tok) >= 3 and tok not in STOPWORDS:
                word_counter[tok] += 1
        for n in ngram_counters:
            if len(sent_tokens) < n:
                continue
            for i in range(len(sent_tokens) - n + 1):
                window = sent_tokens[i:i + n]
                if window[0] in STOPWORDS or window[-1] in STOPWORDS:
                    continue
                non_stop = sum(1 for t in window if t not in STOPWORDS)
                if non_stop < max(2, n - 1):
                    continue
                if any(len(t) < 2 for t in window):
                    continue
                ngram_counters[n][" ".join(window)] += 1

    total = sum(word_counter.values())
    top_words = [{"word": w, "count": c,
                  "density_pct": round(c / total * 100, 3) if total else 0}
                 for w, c in word_counter.most_common(top_n)]
    phrases_by_n = {n: [{"phrase": p, "count": c}
                        for p, c in ctr.most_common(top_n)]
                    for n, ctr in ngram_counters.items()}
    combined = Counter()
    for n, ctr in ngram_counters.items():
        for p, c in ctr.items():
            if c >= 2:
                combined[p] += c * n
    top_phrases = [{"phrase": p, "score": s}
                   for p, s in combined.most_common(top_n)]
    return {"word_count": total, "top_words": top_words,
            "phrases_by_length": phrases_by_n, "top_phrases": top_phrases}


def classify_page_type(url: str, title: str, body_text: str) -> list[str]:
    path = urlparse(url).path.lower() or "/"
    matched = []
    haystack = f"{title}\n{body_text}".lower()
    for name, url_patterns, body_kws in PAGE_TYPE_RULES:
        url_match = any(re.search(p, path) for p in url_patterns)
        body_match = (bool(body_kws)
                      and any(kw.lower() in haystack for kw in body_kws))
        if url_match or body_match:
            matched.append(name)
    return matched or ["other"]


def detect_quran_topics(url: str, title: str, body_text: str) -> list[str]:
    hay = f"{url}\n{title}\n{body_text}".lower()
    return [topic for topic, kws in QURAN_TOPICS.items()
            if any(kw.lower() in hay for kw in kws)]


def extract_trust_signals(soup: BeautifulSoup, body_text: str) -> dict:
    text_l = body_text.lower()
    has_whatsapp = bool(soup.find("a", href=re.compile(
        r"(wa\.me|whatsapp\.com|api\.whatsapp)", re.I)))
    has_phone = bool(soup.find("a", href=re.compile(r"^tel:", re.I)))
    has_email = bool(soup.find("a", href=re.compile(r"^mailto:", re.I)))
    has_form = bool(soup.find("form"))
    has_price = bool(PRICE_RE.search(body_text))
    has_trial = any(kw in text_l for kw in [
        "free trial", "book a trial", "try free", "trial class",
        "تجربة مجانية", "حصة مجانية", "احجز تجربة"])
    has_video = bool(soup.find("iframe", src=re.compile(
        r"(youtube|youtu\.be|vimeo|wistia)", re.I))) or bool(soup.find("video"))
    has_testimonials = any(kw in text_l for kw in [
        "testimonial", "what our students say", "what parents say",
        "آراء طلابنا", "شهادات", "آراء العملاء",
    ]) or bool(soup.find(class_=re.compile(r"testimonial|review", re.I)))
    page_str = str(soup).lower()
    has_trustpilot = "trustpilot.com" in page_str
    has_chat = any(s in page_str for s in [
        "intercom", "tawk.to", "drift.com", "crisp.chat", "tidio", "zendesk",
        "freshchat", "livechat"])
    social = []
    for net, pat in [
        ("facebook", r"facebook\.com/(?!sharer|share|plugins)"),
        ("instagram", r"instagram\.com/"),
        ("youtube", r"youtube\.com/(channel|user|c/|@)"),
        ("twitter", r"(twitter\.com|x\.com)/"),
        ("tiktok", r"tiktok\.com/@"),
        ("linkedin", r"linkedin\.com/(company|in)"),
    ]:
        if soup.find("a", href=re.compile(pat, re.I)):
            social.append(net)
    return {
        "has_whatsapp": has_whatsapp, "has_phone_link": has_phone,
        "has_email_link": has_email, "has_form": has_form,
        "has_price_visible": has_price, "has_free_trial_cta": has_trial,
        "has_video": has_video, "has_testimonials_block": has_testimonials,
        "has_trustpilot": has_trustpilot, "has_chat_widget": has_chat,
        "social_networks": social,
    }


def extract_performance(soup: BeautifulSoup, headers: dict,
                        size_bytes: int, load_ms: float,
                        status_code: int) -> dict:
    images = soup.find_all("img")
    images_no_alt = sum(1 for i in images if not i.get("alt", "").strip())
    images_lazy = sum(1 for i in images if i.get("loading", "") == "lazy")
    modern_imgs = sum(1 for i in images
                      if any(ext in (i.get("src", "")
                                     + " " + i.get("srcset", "")).lower()
                             for ext in [".webp", ".avif"]))
    picture_tags = len(soup.find_all("picture"))
    head = soup.find("head")
    rb_scripts = 0
    if head:
        for s in head.find_all("script", src=True):
            if not (s.has_attr("async") or s.has_attr("defer")
                    or s.get("type") == "module"):
                rb_scripts += 1
    rb_css = 0
    for link in soup.find_all("link", attrs={"rel": "stylesheet"}):
        media = link.get("media", "all")
        if media in ("all", "screen", ""):
            rb_css += 1
    scripts_total = len(soup.find_all("script"))
    inline_scripts = sum(1 for s in soup.find_all("script") if not s.get("src"))
    return {
        "status_code": status_code,
        "page_size_kb": round(size_bytes / 1024, 2),
        "load_time_ms": round(load_ms, 2),
        "images_total": len(images),
        "images_without_alt": images_no_alt,
        "images_lazy_loaded": images_lazy,
        "images_modern_format": modern_imgs,
        "picture_tags": picture_tags,
        "scripts_total": scripts_total,
        "inline_scripts": inline_scripts,
        "render_blocking_scripts": rb_scripts,
        "render_blocking_css": rb_css,
        "gzip_enabled": "gzip" in headers.get("Content-Encoding", "").lower(),
        "brotli_enabled": "br" in headers.get("Content-Encoding", "").lower(),
        "server": headers.get("Server", ""),
        "content_type": headers.get("Content-Type", ""),
        "cache_control": headers.get("Cache-Control", ""),
    }


def assess_indexability(page: dict, meta: dict, word_count: int,
                        robots_allowed: bool, inbound_count: int,
                        from_sitemap: bool) -> dict:
    reasons: list[str] = []
    signals: dict = {}
    status = page.get("status_code", 0)
    signals["status_code"] = status
    if status != 200:
        reasons.append(f"HTTP status {status} (Google indexes only 200)")
    if not robots_allowed:
        reasons.append("Blocked by robots.txt")
    signals["robots_txt_allowed"] = robots_allowed
    robots_meta = (meta.get("meta_robots") or "").lower()
    x_robots = (page.get("response_headers", {}).get(
        "X-Robots-Tag", "") or "").lower()
    signals["meta_robots"] = robots_meta
    signals["x_robots_tag"] = x_robots
    if "noindex" in robots_meta:
        reasons.append("meta robots = noindex")
    if "noindex" in x_robots:
        reasons.append("X-Robots-Tag header = noindex")
    canonical = (meta.get("canonical") or "").strip()
    final_norm = page.get("final_url_norm", "")
    if canonical:
        try:
            canon_norm = normalize_url(canonical)
        except Exception:
            canon_norm = canonical
        signals["canonical"] = canon_norm
        if canon_norm and canon_norm != final_norm:
            reasons.append(f"Canonicalized to another URL ({canon_norm})")
    else:
        signals["canonical"] = ""
    signals["word_count"] = word_count
    if status == 200 and word_count < 100:
        reasons.append(f"Thin content ({word_count} words — risk of soft 404)")
    signals["inbound_internal_links"] = inbound_count
    signals["from_sitemap"] = from_sitemap
    if inbound_count == 0 and not from_sitemap:
        reasons.append("Orphan page (no internal links, not in sitemap)")
    hard_blockers = [r for r in reasons
                     if not r.startswith("Thin content")
                     and not r.startswith("Orphan")]
    indexable = len(hard_blockers) == 0
    if indexable and reasons:
        verdict = "indexable_with_warnings"
    elif indexable:
        verdict = "indexable"
    else:
        verdict = "not_indexable"
    return {"verdict": verdict, "indexable": indexable,
            "reasons": reasons, "signals": signals}


# ============================================================================
# PAGESPEED INSIGHTS API (optional)
# ============================================================================

def psi_enabled() -> bool:
    return bool(os.environ.get("PAGESPEED_API_KEY"))


def run_psi(url: str, strategy: str = "mobile") -> dict | None:
    key = os.environ.get("PAGESPEED_API_KEY")
    if not key:
        return None
    try:
        r = requests.get(PSI_ENDPOINT, params={
            "url": url, "key": key, "strategy": strategy,
            "category": ["performance", "seo", "accessibility",
                         "best-practices"],
        }, timeout=120)
        if r.status_code != 200:
            return {"error": f"HTTP {r.status_code}: {r.text[:200]}"}
        data = r.json()
        lh = data.get("lighthouseResult", {})
        cats = lh.get("categories", {})
        audits = lh.get("audits", {})

        def score(k):
            v = cats.get(k, {}).get("score")
            return round(v * 100, 1) if isinstance(v, (int, float)) else None

        def aval(k):
            return audits.get(k, {}).get("displayValue", "")

        return {
            "strategy": strategy,
            "performance_score": score("performance"),
            "seo_score": score("seo"),
            "accessibility_score": score("accessibility"),
            "best_practices_score": score("best-practices"),
            "lcp": aval("largest-contentful-paint"),
            "cls": aval("cumulative-layout-shift"),
            "fcp": aval("first-contentful-paint"),
            "tbt": aval("total-blocking-time"),
            "speed_index": aval("speed-index"),
            "tti": aval("interactive"),
        }
    except Exception as e:
        return {"error": f"{type(e).__name__}: {e}"}


# ============================================================================
# PAGE ANALYSIS + DOMAIN AGGREGATION
# ============================================================================

def analyze_page(page: dict, inbound_links: dict,
                 robots: RobotsChecker) -> dict:
    soup = page["soup"]
    base_url = page["final_url"]
    meta = extract_meta(soup)
    headings_data = extract_headings(soup)
    links = extract_links(soup, base_url)
    schema = extract_schema(soup)
    hreflang = extract_hreflang(soup)
    keywords = extract_ngrams(soup)
    body_text = soup.get_text(" ", strip=True)
    page_types = classify_page_type(base_url, meta["title"], body_text)
    topics = detect_quran_topics(base_url, meta["title"], body_text)
    trust = extract_trust_signals(soup, body_text)
    perf = extract_performance(soup, page["response_headers"],
                                page["size_bytes"], page["load_ms"],
                                page["status_code"])
    inbound_count = len(inbound_links.get(page["final_url_norm"], []))
    robots_allowed = robots.can_fetch(base_url)
    indexability = assess_indexability(page, meta, keywords["word_count"],
                                        robots_allowed, inbound_count,
                                        page["from_sitemap"])
    return {
        "url": page["url"], "final_url": page["final_url"],
        "final_url_norm": page["final_url_norm"], "depth": page["depth"],
        "discovered_via": page["discovered_via"],
        "from_sitemap": page["from_sitemap"],
        "status_code": page["status_code"],
        "meta": meta, "headings": headings_data["headings"],
        "heading_counts": headings_data["counts"],
        "links": {
            "internal_count": links["internal_count"],
            "external_count": links["external_count"],
            "nofollow_count": links["nofollow_count"],
            "internal_sample": links["internal"][:15],
            "external_sample": links["external"][:15],
            "anchor_text_sample": links["anchor_texts"][:20],
        },
        "schema": schema, "hreflang": hreflang, "keywords": keywords,
        "page_types": page_types, "quran_topics": topics,
        "trust": trust, "performance": perf,
        "indexability": indexability,
        "inbound_internal_links_count": inbound_count,
    }


def analyze_domain(start_url: str, max_pages: int, delay: float,
                   psi_on: bool) -> dict:
    print(f"\n[+] Crawling {start_url} (max {max_pages} pages)...")
    crawl_result = crawl(start_url, max_pages=max_pages,
                          max_depth=DEFAULT_MAX_DEPTH, delay=delay,
                          progress=print)
    print(f"    Crawled {len(crawl_result['pages'])} pages, "
          f"{len(crawl_result['errors'])} errors, "
          f"sitemap had {len(crawl_result['sitemap_entries'])} URLs")
    inbound = {k: set(v) for k, v in crawl_result["inbound_links"].items()}
    robots = crawl_result["robots"]
    analyzed = []
    for p in crawl_result["pages"]:
        try:
            analyzed.append(analyze_page(p, inbound, robots))
        except Exception as e:
            print(f"    [!] analyze failed for {p['url']}: "
                  f"{type(e).__name__}: {e}")
    psi_result = None
    if psi_on:
        print(f"    Running PageSpeed Insights on {start_url}...")
        psi_result = run_psi(start_url, strategy="mobile")
        if psi_result and "error" not in psi_result:
            print(f"    PSI: perf={psi_result['performance_score']} "
                  f"seo={psi_result['seo_score']}")
    return {
        "start_url": start_url, "domain": crawl_result["domain"],
        "robots": robots, "sitemap_entries": crawl_result["sitemap_entries"],
        "pages": analyzed, "errors": crawl_result["errors"],
        "pagespeed": psi_result,
    }


def aggregate_domain(domain_data: dict) -> dict:
    pages = domain_data["pages"]
    schema_types: Counter = Counter()
    page_types: Counter = Counter()
    topics: Counter = Counter()
    hreflang_langs: set = set()
    phrase_scores: Counter = Counter()
    word_counts: Counter = Counter()
    trust_any: dict = {}
    perf_totals = {"render_blocking_scripts": 0, "render_blocking_css": 0,
                   "images_total": 0, "images_without_alt": 0,
                   "images_lazy_loaded": 0, "images_modern_format": 0,
                   "load_time_ms_sum": 0.0, "page_size_kb_sum": 0.0,
                   "gzip_pages": 0, "brotli_pages": 0}
    indexable_count = warning_count = not_indexable_count = 0
    not_idx_reasons: Counter = Counter()
    orphans = 0
    for p in pages:
        for t in p["schema"]["all_types"]:
            schema_types[t] += 1
        for t in p["page_types"]:
            page_types[t] += 1
        for t in p["quran_topics"]:
            topics[t] += 1
        for l in p["hreflang"]["languages"]:
            hreflang_langs.add(l)
        for entry in p["keywords"]["top_phrases"][:40]:
            phrase_scores[entry["phrase"]] += entry["score"]
        for entry in p["keywords"]["top_words"][:30]:
            word_counts[entry["word"]] += entry["count"]
        for k, v in p["trust"].items():
            if isinstance(v, bool):
                trust_any[k] = trust_any.get(k, False) or v
            elif isinstance(v, list):
                trust_any.setdefault(k, set()).update(v)
        perf = p["performance"]
        perf_totals["render_blocking_scripts"] += perf["render_blocking_scripts"]
        perf_totals["render_blocking_css"] += perf["render_blocking_css"]
        perf_totals["images_total"] += perf["images_total"]
        perf_totals["images_without_alt"] += perf["images_without_alt"]
        perf_totals["images_lazy_loaded"] += perf["images_lazy_loaded"]
        perf_totals["images_modern_format"] += perf["images_modern_format"]
        perf_totals["load_time_ms_sum"] += perf["load_time_ms"]
        perf_totals["page_size_kb_sum"] += perf["page_size_kb"]
        if perf["gzip_enabled"]:
            perf_totals["gzip_pages"] += 1
        if perf["brotli_enabled"]:
            perf_totals["brotli_pages"] += 1
        v = p["indexability"]["verdict"]
        if v == "indexable":
            indexable_count += 1
        elif v == "indexable_with_warnings":
            warning_count += 1
        else:
            not_indexable_count += 1
            for r in p["indexability"]["reasons"]:
                not_idx_reasons[r.split("(")[0].strip()] += 1
        if p["indexability"]["signals"].get("inbound_internal_links", 0) == 0:
            orphans += 1
    n = max(len(pages), 1)
    trust_ser = {k: (sorted(list(v)) if isinstance(v, set) else v)
                 for k, v in trust_any.items()}
    return {
        "domain": domain_data["domain"],
        "pages_crawled": len(pages),
        "sitemap_total": len(domain_data["sitemap_entries"]),
        "robots_txt_available": domain_data["robots"].available,
        "robots_sitemaps": domain_data["robots"].sitemaps,
        "schema_types": dict(schema_types),
        "schema_types_unique": sorted(schema_types.keys()),
        "page_types": dict(page_types),
        "quran_topics": dict(topics),
        "hreflang_languages": sorted(hreflang_langs),
        "top_phrases": [{"phrase": p, "score": s}
                        for p, s in phrase_scores.most_common(80)],
        "top_words": [{"word": w, "count": c}
                      for w, c in word_counts.most_common(60)],
        "trust": trust_ser,
        "performance_avg": {
            "load_time_ms": round(perf_totals["load_time_ms_sum"] / n, 1),
            "page_size_kb": round(perf_totals["page_size_kb_sum"] / n, 1),
            "render_blocking_scripts_total":
                perf_totals["render_blocking_scripts"],
            "render_blocking_css_total": perf_totals["render_blocking_css"],
            "images_without_alt_total": perf_totals["images_without_alt"],
            "images_total": perf_totals["images_total"],
            "lazy_loaded_images": perf_totals["images_lazy_loaded"],
            "modern_format_images": perf_totals["images_modern_format"],
            "gzip_coverage_pct": round(perf_totals["gzip_pages"] / n * 100, 1),
            "brotli_coverage_pct": round(perf_totals["brotli_pages"] / n * 100, 1),
        },
        "indexability_summary": {
            "indexable": indexable_count,
            "indexable_with_warnings": warning_count,
            "not_indexable": not_indexable_count,
            "orphan_pages": orphans,
            "common_problems": dict(not_idx_reasons.most_common()),
        },
    }


# ============================================================================
# GAP ANALYSIS + MARKDOWN REPORT
# ============================================================================

def compute_gap(you: dict, competitor: dict) -> dict:
    your_schema = set(you["schema_types_unique"])
    comp_schema = set(competitor["schema_types_unique"])
    your_topics = set(you["quran_topics"].keys())
    comp_topics = set(competitor["quran_topics"].keys())
    your_pt = set(you["page_types"].keys())
    comp_pt = set(competitor["page_types"].keys())
    your_langs = set(you["hreflang_languages"])
    comp_langs = set(competitor["hreflang_languages"])
    your_phrases = {p["phrase"] for p in you["top_phrases"]}
    phrases_to_target = [p for p in competitor["top_phrases"][:40]
                         if p["phrase"] not in your_phrases][:25]
    trust_gap = []
    for key, val in competitor["trust"].items():
        if isinstance(val, bool) and val and not you["trust"].get(key):
            trust_gap.append(key)
        elif isinstance(val, list):
            missing = set(val) - set(you["trust"].get(key, []) or [])
            if missing:
                trust_gap.append(f"{key}: missing {sorted(missing)}")
    perf_gap = []
    py, pc = you["performance_avg"], competitor["performance_avg"]
    if pc["load_time_ms"] < py["load_time_ms"] * 0.85:
        perf_gap.append(f"Competitor avg load {pc['load_time_ms']}ms vs you "
                        f"{py['load_time_ms']}ms")
    if pc["page_size_kb"] < py["page_size_kb"] * 0.85:
        perf_gap.append(f"Competitor avg page size {pc['page_size_kb']}KB vs "
                        f"you {py['page_size_kb']}KB")
    if (pc["modern_format_images"] > py["modern_format_images"]
            and pc["modern_format_images"] > 0):
        perf_gap.append("Competitor uses more WebP/AVIF images than you")
    if pc["brotli_coverage_pct"] > py["brotli_coverage_pct"] + 20:
        perf_gap.append("Competitor uses Brotli compression; you don't")
    sitemap_gap = ""
    if competitor["sitemap_total"] > you["sitemap_total"] * 1.5:
        sitemap_gap = (f"Competitor sitemap has {competitor['sitemap_total']} "
                       f"URLs vs your {you['sitemap_total']} — bigger content "
                       "footprint")
    return {
        "schema_missing": sorted(comp_schema - your_schema),
        "topics_missing": sorted(comp_topics - your_topics),
        "page_types_missing": sorted(comp_pt - your_pt),
        "languages_missing": sorted(comp_langs - your_langs),
        "phrases_to_target": phrases_to_target,
        "trust_elements_missing": trust_gap,
        "performance_gap": perf_gap,
        "sitemap_gap": sitemap_gap,
    }


def _build_actions(gap: dict, you: dict, competitor: dict) -> list[str]:
    items = []
    if gap["schema_missing"]:
        priority = [t for t in ["Course", "Organization", "FAQPage", "Review",
                                "AggregateRating", "BreadcrumbList", "Person",
                                "VideoObject"]
                    if t in gap["schema_missing"]]
        if priority:
            items.append(f"**Schema.org**: أضف JSON-LD لأنواع {priority} — "
                         "أهمها `Course` و `Organization` و `FAQPage` لظهور "
                         "rich snippets في Google.")
    topic_phrases = {
        "tajweed": "صفحات/مقالات عن أحكام التجويد",
        "hifz_memorization": "صفحات/برامج تحفيظ القرآن",
        "tafsir": "صفحات/دروس تفسير",
        "arabic_language": "كورسات اللغة العربية",
        "ijazah": "صفحة Ijazah program",
        "kids": "صفحة Quran for Kids مخصصة",
        "women_female_teachers": "صفحة Female Teachers للأخوات",
        "noorani_qaida": "صفحة Noorani Qaida للمبتدئين",
        "ramadan_seasonal": "محتوى موسمي لرمضان",
        "egyptian_teachers": "إبراز خلفية المعلمين الأزهرية",
    }
    for t in gap["topics_missing"]:
        items.append(f"**Topic**: {topic_phrases.get(t, t)} — المنافس بيغطيه "
                     "وانت لأ.")
    page_actions = {
        "pricing": "أنشئ صفحة Pricing واضحة بالخطط والأسعار",
        "teachers": "أنشئ صفحات Teachers بسير ذاتية وصور",
        "free_trial": "أضف صفحة Free Trial مخصصة بـ booking widget",
        "faq": "أضف صفحة FAQ + استخدم FAQPage schema",
        "testimonials": "أضف صفحة Testimonials + Review schema",
        "blog_post": "ابدأ مدونة بمحتوى منتظم لاستهداف long-tail keywords",
    }
    for pt in gap["page_types_missing"]:
        if pt in page_actions:
            items.append(f"**Page**: {page_actions[pt]}.")
    if gap["languages_missing"]:
        items.append(f"**i18n**: أضف نسخ بـ hreflang للغات: "
                     f"{', '.join(gap['languages_missing'])} لاستهداف الجمهور "
                     "العالمي.")
    if gap["phrases_to_target"]:
        sample = [p["phrase"] for p in gap["phrases_to_target"][:8]]
        items.append("**Keywords**: استخدم في محتواك العبارات الآتية (مش مجرد "
                     "كلمات): " + ", ".join(f"`{s}`" for s in sample))
    for elem in gap["trust_elements_missing"]:
        items.append(f"**Trust**: أضف `{elem}` للموقع.")
    for perf in gap["performance_gap"]:
        items.append(f"**Perf**: {perf}")
    if you["indexability_summary"]["orphan_pages"] > 5:
        items.append(f"**Internal linking**: عندك "
                     f"{you['indexability_summary']['orphan_pages']} صفحة يتيمة "
                     "— اربطها من الـ navigation أو من صفحات ذات صلة.")
    if you["indexability_summary"]["not_indexable"] > 0:
        items.append(f"**Indexability**: راجع "
                     f"{you['indexability_summary']['not_indexable']} صفحة غير "
                     "قابلة للأرشفة (شوف indexability CSV لمعرفة السبب).")
    return items


def _bullets(items: list) -> str:
    return "\n".join(f"- {i}" for i in items) if items else "_(لا فجوة)_"


def generate_markdown_report(you: dict, competitor: dict, gap: dict) -> str:
    ts = datetime.now().strftime("%Y-%m-%d %H:%M")
    md = [
        f"# Gap Report — كيف تتقدم على `{competitor['domain']}`",
        f"_Generated: {ts}  |  Your domain: `{you['domain']}`_\n",
        "## 1. Snapshot",
        f"| | You ({you['domain']}) | Competitor ({competitor['domain']}) |",
        "|---|---|---|",
        f"| Pages crawled | {you['pages_crawled']} | "
        f"{competitor['pages_crawled']} |",
        f"| Sitemap URLs | {you['sitemap_total']} | "
        f"{competitor['sitemap_total']} |",
        f"| Schema.org types | {len(you['schema_types_unique'])} | "
        f"{len(competitor['schema_types_unique'])} |",
        f"| Quran topics covered | {len(you['quran_topics'])} | "
        f"{len(competitor['quran_topics'])} |",
        f"| Page types | {len(you['page_types'])} | "
        f"{len(competitor['page_types'])} |",
        f"| Languages (hreflang) | {len(you['hreflang_languages'])} | "
        f"{len(competitor['hreflang_languages'])} |",
        f"| Avg load time | {you['performance_avg']['load_time_ms']} ms | "
        f"{competitor['performance_avg']['load_time_ms']} ms |",
        f"| Indexable pages | {you['indexability_summary']['indexable']} | "
        f"{competitor['indexability_summary']['indexable']} |\n",
        "## 2. Schema.org / Structured Data Gap",
        "Types المنافس مستخدمها وانت لأ (هتخسر rich snippets):\n",
        _bullets(gap["schema_missing"]) + "\n",
        "## 3. Topic Coverage Gap (Quran niche)",
        "مواضيع المنافس بيغطيها وانت لأ:\n",
        _bullets(gap["topics_missing"]) + "\n",
        "## 4. Page-Type Gap",
        "أنواع صفحات المنافس عنده وانت لأ:\n",
        _bullets(gap["page_types_missing"]) + "\n",
        "## 5. Language / i18n Gap",
        "لغات (hreflang) المنافس بيدعمها وانت لأ:\n",
        _bullets(gap["languages_missing"]) + "\n",
        "## 6. Keyword Phrase Gap",
        "أهم العبارات (٢-٤ كلمات) عند المنافس ومش عندك — استهدفها:\n",
    ]
    if gap["phrases_to_target"]:
        for p in gap["phrases_to_target"]:
            md.append(f"- **{p['phrase']}** (score: {p['score']})")
    else:
        md.append("_(لا فجوة)_")
    md.append("")
    md.append("## 7. Trust & Conversion Elements Gap")
    md.append("عناصر ثقة وتحويل عند المنافس وانت ناقصها:\n")
    md.append(_bullets(gap["trust_elements_missing"]) + "\n")
    md.append("## 8. Performance Gap")
    md.append(_bullets(gap["performance_gap"]) + "\n")
    if gap["sitemap_gap"]:
        md.append("## 9. Content Footprint")
        md.append(gap["sitemap_gap"] + "\n")
    md.append("## 10. Action Items (مرتبة بالأولوية)")
    for i, a in enumerate(_build_actions(gap, you, competitor), 1):
        md.append(f"{i}. {a}")
    md.append("")
    md.append("## 11. Indexability Snapshot")
    md.append(f"- لك: {you['indexability_summary']['indexable']} indexable, "
              f"{you['indexability_summary']['indexable_with_warnings']} مع "
              "تحذيرات, "
              f"{you['indexability_summary']['not_indexable']} غير قابلة, "
              f"{you['indexability_summary']['orphan_pages']} يتيمة")
    md.append(f"- المنافس: {competitor['indexability_summary']['indexable']} "
              "indexable, "
              f"{competitor['indexability_summary']['indexable_with_warnings']}"
              " مع تحذيرات, "
              f"{competitor['indexability_summary']['not_indexable']} غير "
              "قابلة, "
              f"{competitor['indexability_summary']['orphan_pages']} يتيمة")
    if you["indexability_summary"]["common_problems"]:
        md.append("\n**أهم مشاكل الأرشفة عندك:**")
        for r, c in you["indexability_summary"]["common_problems"].items():
            md.append(f"- {r} — في {c} صفحة")
    return "\n".join(md)


# ============================================================================
# OUTPUT WRITERS
# ============================================================================

def flatten_page_for_csv(p: dict) -> dict:
    meta, counts = p["meta"], p["heading_counts"]
    perf, idx = p["performance"], p["indexability"]
    return {
        "url": p["final_url"], "depth": p["depth"],
        "discovered_via": p["discovered_via"],
        "from_sitemap": p["from_sitemap"],
        "status_code": p["status_code"],
        "indexable_verdict": idx["verdict"],
        "indexable": idx["indexable"],
        "indexability_reasons": " | ".join(idx["reasons"]),
        "meta_robots": meta["meta_robots"],
        "canonical": meta["canonical"],
        "canonical_self": (idx["signals"].get("canonical", "")
                           in ["", p["final_url_norm"]]),
        "lang": meta["lang"], "title": meta["title"],
        "title_length": meta["title_length"],
        "meta_description": meta["meta_description"],
        "desc_length": len(meta["meta_description"]),
        "h1_count": counts["h1_count"], "h2_count": counts["h2_count"],
        "h3_count": counts["h3_count"],
        "total_headings": counts["total_headings"],
        "word_count": p["keywords"]["word_count"],
        "internal_links": p["links"]["internal_count"],
        "external_links": p["links"]["external_count"],
        "inbound_internal_links": p["inbound_internal_links_count"],
        "page_types": ", ".join(p["page_types"]),
        "quran_topics": ", ".join(p["quran_topics"]),
        "schema_types": ", ".join(p["schema"]["all_types"]),
        "hreflang_count": p["hreflang"]["count"],
        "hreflang_languages": ", ".join(p["hreflang"]["languages"]),
        "page_size_kb": perf["page_size_kb"],
        "load_time_ms": perf["load_time_ms"],
        "images_total": perf["images_total"],
        "images_without_alt": perf["images_without_alt"],
        "images_lazy": perf["images_lazy_loaded"],
        "images_modern_format": perf["images_modern_format"],
        "render_blocking_scripts": perf["render_blocking_scripts"],
        "render_blocking_css": perf["render_blocking_css"],
        "gzip": perf["gzip_enabled"], "brotli": perf["brotli_enabled"],
        "has_price": p["trust"]["has_price_visible"],
        "has_free_trial_cta": p["trust"]["has_free_trial_cta"],
        "has_whatsapp": p["trust"]["has_whatsapp"],
        "has_testimonials": p["trust"]["has_testimonials_block"],
        "has_chat_widget": p["trust"]["has_chat_widget"],
        "social_networks": ", ".join(p["trust"]["social_networks"]),
        "top_5_phrases": " | ".join(
            x["phrase"] for x in p["keywords"]["top_phrases"][:5]),
    }


def write_domain_outputs(domain_result: dict, summary: dict,
                          output_dir: Path, timestamp: str) -> list[Path]:
    domain_safe = safe_filename(domain_result["domain"])
    paths = []

    pages_csv = output_dir / f"pages_{domain_safe}_{timestamp}.csv"
    pd.DataFrame([flatten_page_for_csv(p) for p in domain_result["pages"]]
                 ).to_csv(pages_csv, index=False, encoding="utf-8-sig")
    paths.append(pages_csv)

    phrases_csv = output_dir / f"phrases_{domain_safe}_{timestamp}.csv"
    pd.DataFrame(summary["top_phrases"]).to_csv(
        phrases_csv, index=False, encoding="utf-8-sig")
    paths.append(phrases_csv)

    if domain_result["sitemap_entries"]:
        sitemap_csv = output_dir / f"sitemap_{domain_safe}_{timestamp}.csv"
        pd.DataFrame(domain_result["sitemap_entries"]).to_csv(
            sitemap_csv, index=False, encoding="utf-8-sig")
        paths.append(sitemap_csv)

    indexability_csv = output_dir / f"indexability_{domain_safe}_{timestamp}.csv"
    idx_rows = [{
        "url": p["final_url"],
        "verdict": p["indexability"]["verdict"],
        "indexable": p["indexability"]["indexable"],
        "reasons": " | ".join(p["indexability"]["reasons"]) or "OK",
        "status_code": p["status_code"],
        "meta_robots": p["meta"]["meta_robots"],
        "canonical": p["meta"]["canonical"],
        "word_count": p["keywords"]["word_count"],
        "inbound_links": p["inbound_internal_links_count"],
        "from_sitemap": p["from_sitemap"],
    } for p in domain_result["pages"]]
    pd.DataFrame(idx_rows).to_csv(indexability_csv, index=False,
                                  encoding="utf-8-sig")
    paths.append(indexability_csv)
    return paths


def serialize_domain(d: dict) -> dict:
    out = {
        "start_url": d["start_url"], "domain": d["domain"],
        "robots": {
            "available": d["robots"].available,
            "status_code": d["robots"].status_code,
            "sitemaps_declared": d["robots"].sitemaps,
            "raw": d["robots"].raw[:2000],
        },
        "sitemap_entries": d["sitemap_entries"],
        "errors": d["errors"], "pagespeed": d["pagespeed"],
        "pages": [{k: v for k, v in p.items() if k not in ("soup", "html")}
                  for p in d["pages"]],
    }
    return out


# ============================================================================
# MAIN
# ============================================================================

def read_urls(path: Path) -> list[str]:
    if not path.exists():
        return []
    return [l.strip() for l in path.read_text(encoding="utf-8").splitlines()
            if l.strip() and not l.strip().startswith("#")]


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description="Competitor SEO Analyzer v2")
    parser.add_argument("--max-pages", type=int, default=DEFAULT_MAX_PAGES)
    parser.add_argument("--delay", type=float, default=DEFAULT_DELAY)
    parser.add_argument("--your-site", type=Path,
                        default=Path(__file__).parent / "your-site.txt")
    parser.add_argument("--competitors", type=Path,
                        default=Path(__file__).parent / "competitors.txt")
    parser.add_argument("--output-dir", type=Path,
                        default=Path(__file__).parent / "output")
    args = parser.parse_args(argv)

    args.output_dir.mkdir(exist_ok=True)
    timestamp = datetime.now().strftime("%Y%m%d_%H%M%S")
    psi_on = psi_enabled()
    print("[+] PageSpeed Insights API "
          + ("enabled" if psi_on
             else "disabled — set PAGESPEED_API_KEY to enable"))

    your_urls = read_urls(args.your_site)
    competitor_urls = read_urls(args.competitors)
    if not your_urls and not competitor_urls:
        print(f"[!] No URLs in {args.your_site} or {args.competitors}")
        return 1

    your_result = your_summary = None
    if your_urls:
        print(f"\n{'=' * 70}\n[YOUR SITE] {your_urls[0]}\n{'=' * 70}")
        your_result = analyze_domain(your_urls[0], args.max_pages, args.delay,
                                      psi_on)
        your_summary = aggregate_domain(your_result)
        outs = write_domain_outputs(your_result, your_summary,
                                     args.output_dir, timestamp)
        print(f"    Outputs: {', '.join(p.name for p in outs)}")

    competitor_results = []
    competitor_summaries = []
    for url in competitor_urls:
        print(f"\n{'=' * 70}\n[COMPETITOR] {url}\n{'=' * 70}")
        try:
            res = analyze_domain(url, args.max_pages, args.delay, psi_on)
            summ = aggregate_domain(res)
            outs = write_domain_outputs(res, summ, args.output_dir, timestamp)
            print(f"    Outputs: {', '.join(p.name for p in outs)}")
            competitor_results.append(res)
            competitor_summaries.append(summ)
        except Exception as e:
            print(f"    [!] Failed: {type(e).__name__}: {e}")

    all_summaries = ([your_summary] if your_summary else []) + competitor_summaries
    if all_summaries:
        comp_csv = args.output_dir / f"_comparison_{timestamp}.csv"
        rows = []
        for s in all_summaries:
            rows.append({
                "domain": s["domain"],
                "pages_crawled": s["pages_crawled"],
                "sitemap_urls": s["sitemap_total"],
                "robots_txt": s["robots_txt_available"],
                "schema_types_count": len(s["schema_types_unique"]),
                "schema_types": ", ".join(s["schema_types_unique"]),
                "quran_topics_count": len(s["quran_topics"]),
                "quran_topics": ", ".join(sorted(s["quran_topics"].keys())),
                "page_types_count": len(s["page_types"]),
                "page_types": ", ".join(sorted(s["page_types"].keys())),
                "hreflang_languages": ", ".join(s["hreflang_languages"]),
                "avg_load_ms": s["performance_avg"]["load_time_ms"],
                "avg_size_kb": s["performance_avg"]["page_size_kb"],
                "gzip_pct": s["performance_avg"]["gzip_coverage_pct"],
                "modern_img_pct": round(
                    s["performance_avg"]["modern_format_images"]
                    / max(s["performance_avg"]["images_total"], 1) * 100, 1),
                "indexable": s["indexability_summary"]["indexable"],
                "indexable_warn":
                    s["indexability_summary"]["indexable_with_warnings"],
                "not_indexable": s["indexability_summary"]["not_indexable"],
                "orphan_pages": s["indexability_summary"]["orphan_pages"],
                "has_pricing_page": "pricing" in s["page_types"],
                "has_free_trial_page": "free_trial" in s["page_types"],
                "has_teachers_page": "teachers" in s["page_types"],
                "has_blog": ("blog_index" in s["page_types"]
                             or "blog_post" in s["page_types"]),
                "has_faq_page": "faq" in s["page_types"],
                "trust_whatsapp": s["trust"].get("has_whatsapp", False),
                "trust_free_trial_cta":
                    s["trust"].get("has_free_trial_cta", False),
                "trust_testimonials":
                    s["trust"].get("has_testimonials_block", False),
                "trust_chat_widget":
                    s["trust"].get("has_chat_widget", False),
                "trust_price_visible":
                    s["trust"].get("has_price_visible", False),
                "social_networks":
                    ", ".join(s["trust"].get("social_networks", []) or []),
            })
        pd.DataFrame(rows).to_csv(comp_csv, index=False, encoding="utf-8-sig")
        print(f"\n[+] Comparison table: {comp_csv}")

    if your_summary and competitor_summaries:
        print("\n[+] Generating gap reports vs each competitor...")
        for cs in competitor_summaries:
            gap = compute_gap(your_summary, cs)
            md = generate_markdown_report(your_summary, cs, gap)
            md_path = (args.output_dir
                       / f"GAP_REPORT_{safe_filename(cs['domain'])}_"
                       f"{timestamp}.md")
            md_path.write_text(md, encoding="utf-8")
            print(f"    {md_path.name}")
            gap_json = (args.output_dir
                        / f"gap_{safe_filename(cs['domain'])}_{timestamp}.json")
            gap_json.write_text(json.dumps({
                "you": your_summary["domain"],
                "competitor": cs["domain"], "gap": gap,
            }, ensure_ascii=False, indent=2), encoding="utf-8")

    full_json = args.output_dir / f"_full_results_{timestamp}.json"
    full_json.write_text(json.dumps({
        "timestamp": timestamp,
        "your_site": (serialize_domain(your_result) if your_result else None),
        "competitors": [serialize_domain(r) for r in competitor_results],
        "summaries": {
            "your_site": your_summary,
            "competitors": competitor_summaries,
        },
    }, ensure_ascii=False, indent=2), encoding="utf-8")
    print(f"\n[+] Full results JSON: {full_json}")
    print("\n[✓] Done.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
