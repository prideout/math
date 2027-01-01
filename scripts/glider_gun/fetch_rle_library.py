"""Fetch curated low-period hassler and sparker RLEs from LifeWiki (conwaylife.com)."""

from __future__ import annotations

import json
import pathlib
import re
import time
import urllib.error
import urllib.parse
import urllib.request

API_CANDIDATES = [
    "https://conwaylife.com/w/api.php",
    "https://conwaylife.com/wiki/api.php",
]
API = API_CANDIDATES[0]
PATTERNS_BASE = "https://conwaylife.com/patterns/"
OUT_DIR = pathlib.Path("scripts/glider_gun/rles")

CATEGORIES = [
    "Category:Period-6_oscillators",
    "Category:Period-7_oscillators",
    "Category:Period-9_oscillators",
    "Category:Period-14_oscillators",
    "Category:Period-15_oscillators",
    "Category:Period-16_oscillators",
    "Category:Period-17_oscillators",
    "Category:Period-18_oscillators",
    "Category:Period-19_oscillators",
    "Category:Period-21_oscillators",
    "Category:Period-23_oscillators",
    "Category:Period-2_sparkers",
    "Category:Period-3_sparkers",
    "Category:Period-4_sparkers",
    "Category:Period-5_sparkers",
    "Category:Period-6_sparkers",
    "Category:Period-7_sparkers",
    "Category:Period-8_sparkers",
    "Category:Period-9_sparkers",
    "Category:Sparkers",
    "Category:Hasslers",
    "Category:B-heptomino_hasslers",
    "Category:Honey_farm_hasslers",
    "Category:Pi-heptomino_hasslers",
    "Category:R-pentomino_hasslers",
    "Category:Century_hasslers",
]

DIRECT_PNAMES = [
    "unix",
    "snacker",
    "burloaferimeter",
    "44p72",
    "karelsp15",
    "achimsp16",
    "54p171",
    "cribbage",
    "davidhilbert",
    "merzenichsp18",
    "104p19",
    "p18honeyfarmhassler",
    "charitysp16",
    "p15bheptominohassler",
    "p16bheptominohassler",
    "trueperiod15gun",
    "trueperiod16gun",
    "trueperiod14gun",
    "figureeight",
    "koksgalaxy",
    "pentadecathlon",
    "tumbler",
    "caterer",
    "fumarole",
    "mazing",
    "mold",
    "jam",
    "phoenix1",
    "sparkcoil",
    "queenbeeshuttle",
]

HEADERS = {"User-Agent": "prideout-math-glider-gun-research/1.0 (https://conwaylife.com)"}


def fetch_text(url: str, timeout: float = 15.0) -> str | None:
    req = urllib.request.Request(url, headers=HEADERS)
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return resp.read().decode("utf-8", errors="replace")
    except (urllib.error.URLError, TimeoutError, OSError):
        return None


def get_category_members(cat: str, limit: int = 80) -> list[str]:
    params = urllib.parse.urlencode(
        {
            "action": "query",
            "list": "categorymembers",
            "cmtitle": cat,
            "cmnamespace": "0",
            "cmlimit": str(limit),
            "format": "json",
        }
    )
    raw = fetch_text(f"{API}?{params}")
    if not raw:
        return []
    data = json.loads(raw)
    return [m["title"] for m in data.get("query", {}).get("categorymembers", [])]


def get_wikitext_batch(titles: list[str]) -> dict[str, str]:
    out: dict[str, str] = {}
    for i in range(0, len(titles), 40):
        chunk = titles[i : i + 40]
        params = urllib.parse.urlencode(
            {
                "action": "query",
                "prop": "revisions",
                "rvprop": "content",
                "rvslots": "main",
                "titles": "|".join(chunk),
                "format": "json",
            }
        )
        raw = fetch_text(f"{API}?{params}")
        if not raw:
            continue
        data = json.loads(raw)
        for page in data.get("query", {}).get("pages", {}).values():
            title = page.get("title", "")
            revs = page.get("revisions", [])
            if revs:
                slot = revs[0].get("slots", {}).get("main", {})
                out[title] = slot.get("*", "")
    return out


def extract_pnames_and_rles(wikitext: str) -> tuple[list[str], list[str]]:
    pnames = re.findall(r"\|\s*pname\s*=\s*([A-Za-z0-9_.\-]+)", wikitext)
    pnames += re.findall(r"patterns/([A-Za-z0-9_.\-]+)\.rle", wikitext)
    # Also extract inline RLE blocks from {{EmbedViewer|rle=...}} or <pre>x = ...
    inline_rles: list[str] = []
    for m in re.finditer(r"x\s*=\s*\d+\s*,\s*y\s*=\s*\d+[^\n]*\n([bo0-9$\s]+!)", wikitext):
        inline_rles.append(m.group(0).strip())
    return list(dict.fromkeys(pnames)), inline_rles


def main() -> None:
    global API
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    for cand in API_CANDIDATES:
        probe = fetch_text(f"{cand}?action=query&meta=siteinfo&format=json", timeout=10.0)
        if probe and "query" in probe:
            API = cand
            print(f"Using MediaWiki API: {API}")
            break
    all_titles: dict[str, list[str]] = {}
    unique_titles: set[str] = set()
    for cat in CATEGORIES:
        members = get_category_members(cat, limit=100)
        all_titles[cat] = members
        unique_titles.update(members)
        print(f"{cat}: {len(members)} pages")

    print(f"Fetching wikitext for {len(unique_titles)} unique pages...")
    wikitexts = get_wikitext_batch(sorted(unique_titles))
    print(f"Got wikitext for {len(wikitexts)} pages.")

    pnames: dict[str, str] = {p: p for p in DIRECT_PNAMES}
    saved_inline = 0
    for title, wt in wikitexts.items():
        found_pnames, inline_rles = extract_pnames_and_rles(wt)
        for pn in found_pnames:
            pnames.setdefault(pn, title)
        if not found_pnames and inline_rles:
            slug = re.sub(r"[^a-z0-9_]+", "_", title.lower()).strip("_")
            dest = OUT_DIR / f"inline_{slug}.rle"
            dest.write_text(f"#N {title}\n{inline_rles[0]}\n")
            saved_inline += 1

    print(f"Downloading up to {len(pnames)} .rle files (plus {saved_inline} inline)...")
    downloaded = 0
    skipped = 0
    for pn, title in sorted(pnames.items()):
        dest = OUT_DIR / f"{pn}.rle"
        if dest.exists() and dest.stat().st_size > 10:
            skipped += 1
            continue
        rle = fetch_text(f"{PATTERNS_BASE}{pn}.rle", timeout=10.0)
        if rle and ("rule" in rle.lower() or "!" in rle):
            dest.write_text(rle)
            downloaded += 1
        time.sleep(0.03)

    manifest = {
        "categories": all_titles,
        "downloaded": downloaded,
        "skipped": skipped,
        "inline": saved_inline,
        "total_rle_files": len(list(OUT_DIR.glob("*.rle"))),
    }
    (OUT_DIR / "manifest.json").write_text(json.dumps(manifest, indent=2))
    print(f"Done! Downloaded {downloaded}, inline {saved_inline}, total {manifest['total_rle_files']} RLE files.")


if __name__ == "__main__":
    main()
