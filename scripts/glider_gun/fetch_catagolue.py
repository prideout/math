"""Fetch verified low-period oscillator & hassler patterns from Catagolue textcensus & arXiv:2312.02799."""

from __future__ import annotations

import json
import pathlib
import tarfile
import io
import urllib.error
import urllib.request

from concurrent.futures import ThreadPoolExecutor

OUT_DIR = pathlib.Path("scripts/glider_gun/rles")
HEADERS = {"User-Agent": "prideout-math-research/1.0"}

SYMMETRIES = [
    "C1",
    "C2_1",
    "C2_2",
    "C2_4",
    "C4_1",
    "C4_4",
    "D2_+1",
    "D2_+2",
    "D2_x",
    "D4_+1",
    "D4_+4",
    "D8_1",
]

TARGET_PERIODS = [2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 16, 17, 18, 19, 21, 22, 23]


def fetch_bytes(url: str, timeout: float = 15.0) -> bytes | None:
    req = urllib.request.Request(url, headers=HEADERS)
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            if resp.status == 200:
                return resp.read()
    except (urllib.error.URLError, TimeoutError, OSError) as e:
        print(f"  [skip] {url}: {e}")
    return None


def decode_wechsler(code: str) -> set[tuple[int, int]] | None:
    """Decode Catagolue Wechsler format (after prefix 'xpN_') into cell coordinates."""
    if "_" not in code:
        return None
    body = code.split("_", 1)[1]
    if not body or body.startswith("g") or len(body) > 400:
        # 'g...' is oversized hash-only apgcode, not Wechsler
        if not all(c in "0123456789abcdefghijklmnopqrstuvwxyz" for c in body):
            return None
    cells: set[tuple[int, int]] = set()
    x = 0
    y = 0
    i = 0
    n = len(body)
    while i < n:
        c = body[i]
        i += 1
        if c == "z":
            x = 0
            y += 5
        elif c == "0":
            x += 1
        elif c == "w":
            x += 2
        elif c == "x":
            x += 3
        elif c == "y":
            if i >= n:
                return None
            d = body[i]
            i += 1
            if "0" <= d <= "9":
                x += 4 + (ord(d) - ord("0"))
            elif "a" <= d <= "z":
                x += 4 + 10 + (ord(d) - ord("a"))
            else:
                return None
        else:
            if "1" <= c <= "9":
                val = ord(c) - ord("0")
            elif "a" <= c <= "v":
                val = 10 + (ord(c) - ord("a"))
            else:
                return None
            for bit in range(5):
                if (val >> bit) & 1:
                    cells.add((x, y + bit))
            x += 1
    return cells if cells else None


def cells_to_rle(cells: set[tuple[int, int]]) -> tuple[int, int, str]:
    mx = min(x for x, _ in cells)
    my = min(y for _, y in cells)
    Mx = max(x for x, _ in cells)
    My = max(y for _, y in cells)
    w = Mx - mx + 1
    h = My - my + 1
    rows: list[str] = []
    for y in range(my, My + 1):
        row = ""
        run_ch = ""
        run_len = 0
        for x in range(mx, Mx + 1):
            ch = "o" if (x, y) in cells else "b"
            if ch == run_ch:
                run_len += 1
            else:
                if run_len:
                    row += (str(run_len) if run_len > 1 else "") + run_ch
                run_ch = ch
                run_len = 1
        if run_len and run_ch == "o":
            row += (str(run_len) if run_len > 1 else "") + run_ch
        rows.append(row)
    return w, h, "$".join(rows) + "!"


def fetch_sym_period(args: tuple[str, int]) -> tuple[int, list[tuple[str, int]]]:
    sym, p = args
    url = f"https://catagolue.hatsya.com/textcensus/b3s23/{sym}/xp{p}"
    raw = fetch_bytes(url, timeout=15.0)
    if not raw:
        return p, []
    out: list[tuple[str, int]] = []
    lines = raw.decode("utf-8", errors="replace").splitlines()
    for line in lines[1:]:
        parts = [x.strip().strip('"') for x in line.split(",")]
        if len(parts) < 2:
            continue
        apg, cnt_s = parts[0], parts[1]
        if not apg.startswith(f"xp{p}_"):
            continue
        try:
            cnt = int(cnt_s)
        except ValueError:
            continue
        out.append((apg, cnt))
    return p, out


def main() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    found_by_period: dict[int, dict[str, int]] = {p: {} for p in TARGET_PERIODS}

    tasks = [(sym, p) for sym in SYMMETRIES for p in TARGET_PERIODS]
    print(f"Querying Catagolue for {len(tasks)} (symmetry, period) tables...")
    with ThreadPoolExecutor(max_workers=8) as ex:
        for p, entries in ex.map(fetch_sym_period, tasks):
            for apg, cnt in entries:
                found_by_period[p][apg] = found_by_period[p].get(apg, 0) + cnt

    saved = 0
    summary: dict[str, list[dict[str, object]]] = {}
    for p in TARGET_PERIODS:
        items = sorted(found_by_period[p].items(), key=lambda kv: -kv[1])
        cap = 60 if p >= 14 else 25
        summary[f"p{p}"] = []
        for apg, cnt in items[:cap]:
            cells = decode_wechsler(apg)
            if not cells:
                continue
            w, h, rle = cells_to_rle(cells)
            summary[f"p{p}"].append(
                {"apgcode": apg, "count": cnt, "w": w, "h": h, "pop": len(cells), "rle": rle}
            )
            saved += 1
        print(f"  p={p:2d}: {len(items):5d} unique in Catagolue, decoded {len(summary[f'p{p}'])}")

    (OUT_DIR / "catagolue_oscillators.json").write_text(json.dumps(summary, indent=2))
    print(f"Saved {saved} decoded Catagolue oscillators to {OUT_DIR / 'catagolue_oscillators.json'}")


if __name__ == "__main__":
    main()
