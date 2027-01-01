"""Independent verification of all verified RLEs in workbook/glider-gun-omniperiodicity.md."""

from __future__ import annotations

from collections import Counter

type Cell = tuple[int, int]


def parse_rle(rle: str) -> set[Cell]:
    cells: set[Cell] = set()
    x = y = 0
    num = ""
    for line in rle.strip().splitlines():
        line = line.strip()
        if not line or line.startswith("#") or line.startswith("x"):
            continue
        for ch in line:
            if ch.isdigit():
                num += ch
            elif ch in "bo":
                n = int(num) if num else 1
                num = ""
                if ch == "o":
                    for i in range(n):
                        cells.add((x + i, y))
                x += n
            elif ch == "$":
                n = int(num) if num else 1
                num = ""
                y += n
                x = 0
            elif ch == "!":
                return cells
    return cells


def step(cells: set[Cell]) -> set[Cell]:
    counts: Counter[Cell] = Counter()
    for x, y in cells:
        for dx in (-1, 0, 1):
            for dy in (-1, 0, 1):
                if dx or dy:
                    counts[(x + dx, y + dy)] += 1
    return {c for c, n in counts.items() if n == 3 or (n == 2 and c in cells)}


def components(cells: set[Cell], radius: int = 1) -> list[set[Cell]]:
    rem = set(cells)
    out: list[set[Cell]] = []
    while rem:
        start = next(iter(rem))
        comp = {start}
        stack = [start]
        rem.remove(start)
        while stack:
            x, y = stack.pop()
            for dx in range(-radius, radius + 1):
                for dy in range(-radius, radius + 1):
                    nb = (x + dx, y + dy)
                    if nb in rem:
                        rem.remove(nb)
                        comp.add(nb)
                        stack.append(nb)
        out.append(comp)
    return out


def normalize(cells: set[Cell]) -> frozenset[Cell]:
    if not cells:
        return frozenset()
    mx = min(x for x, _ in cells)
    my = min(y for _, y in cells)
    return frozenset((x - mx, y - my) for x, y in cells)


def d4_canonical(cells: set[Cell]) -> frozenset[Cell]:
    best = None
    pts = list(cells)
    for sx in (-1, 1):
        for sy in (-1, 1):
            for swap in (False, True):
                t = {(sx * (y if swap else x), sy * (x if swap else y)) for x, y in pts}
                nt = normalize(t)
                if best is None or sorted(nt) < sorted(best):
                    best = nt
    assert best is not None
    return best


def bbox(cells: set[Cell]) -> tuple[int, int]:
    xs = [x for x, _ in cells]
    ys = [y for _, y in cells]
    return max(xs) - min(xs) + 1, max(ys) - min(ys) + 1


def phases(rle: str, count: int = 5) -> dict[frozenset[Cell], int]:
    cur = parse_rle(rle)
    out: dict[frozenset[Cell], int] = {}
    for p in range(count):
        out.setdefault(d4_canonical(cur), p)
        cur = step(cur)
    return out


GLIDER_PHASES = set(phases("bo$2bo$3o!", 2))
BLOCK = d4_canonical(parse_rle("2o$2o!"))
SIGNALS = {
    "Herschel": phases("o$3o$obo$2bo!", 5),
    "Pi": phases("3o$obo$obo!", 5),
    "Century": phases("2b2o$3o$bo!", 5),
    "R": phases("b2o$2o$bo!", 5),
}


def check_conduit(
    name: str,
    rle: str,
    target_tick: int,
    expected_signal_name: str,
    expected_gliders: int,
    expected_ash: int,
) -> None:
    expected_phases = SIGNALS[expected_signal_name]
    g0 = parse_rle(rle)
    w, h = bbox(g0)
    comps0 = components(g0)
    # Identify static components (catalysts) vs active seed
    catalysts = [c for c in comps0 if step(c) == c]
    active = [c for c in comps0 if step(c) != c]
    assert len(active) == 1, f"{name}: expected 1 active component, got {len(active)}"
    seed_centroid = (
        sum(x for x, _ in active[0]) / len(active[0]),
        sum(y for _, y in active[0]) / len(active[0]),
    )

    hit_tick = [None] * len(catalysts)
    rec_tick = [None] * len(catalysts)
    cur = g0
    for t in range(1, target_tick + 1):
        cur = step(cur)
        for i, cat in enumerate(catalysts):
            halo = {
                (x + dx, y + dy)
                for x, y in cat
                for dx in (-1, 0, 1)
                for dy in (-1, 0, 1)
            } - cat
            intact = cat.issubset(cur) and halo.isdisjoint(cur)
            if hit_tick[i] is None and not intact:
                hit_tick[i] = t
            elif hit_tick[i] is not None and rec_tick[i] is None and intact:
                rec_tick[i] = t
            elif rec_tick[i] is not None and not intact:
                rec_tick[i] = None  # re-perturbed

    # At target_tick, subtract catalysts and inspect remaining components
    cat_union = set().union(*catalysts)
    assert cat_union.issubset(cur), f"{name}: catalysts missing at t={target_tick}"
    rem = cur - cat_union
    rem_comps = components(rem)
    n_gliders = 0
    n_ash = 0
    sig_comp = None
    sig_phase = None
    for c in rem_comps:
        canon = d4_canonical(c)
        if canon in GLIDER_PHASES:
            n_gliders += 1
        elif canon in expected_phases:
            sig_comp = c
            sig_phase = expected_phases[canon]
        elif canon == BLOCK:
            n_ash += 1
        else:
            raise AssertionError(
                f"{name}: unexpected component of size {len(c)} at t={target_tick}"
            )

    assert sig_comp is not None and sig_phase is not None, (
        f"{name}: expected {expected_signal_name} not found at t={target_tick}"
    )
    assert n_gliders == expected_gliders, f"{name}: gliders {n_gliders} != {expected_gliders}"
    assert n_ash == expected_ash, f"{name}: ash {n_ash} != {expected_ash}"
    assert all(h is not None for h in hit_tick), f"{name}: idle catalyst! hits={hit_tick}"
    assert all(r is not None for r in rec_tick), f"{name}: unrecovered catalyst! rec={rec_tick}"

    sig_centroid = (
        sum(x for x, _ in sig_comp) / len(sig_comp),
        sum(y for _, y in sig_comp) / len(sig_comp),
    )
    disp = abs(sig_centroid[0] - seed_centroid[0]) + abs(sig_centroid[1] - seed_centroid[1])
    print(
        f"[OK] {name}: bbox={w}x{h}, pop={len(g0)}, t={target_tick} "
        f"(phase {sig_phase}, eff_t={target_tick - sig_phase}), "
        f"hits={hit_tick}, rec={rec_tick}, gliders={n_gliders}, ash={n_ash}, "
        f"L1_disp={disp:.1f}"
    )


def check_oscillator(name: str, rle: str, period: int) -> None:
    g0 = parse_rle(rle)
    w, h = bbox(g0)
    cur = g0
    for t in range(1, period + 1):
        cur = step(cur)
        if t < period:
            assert cur != g0, f"{name}: subperiod {t} < {period}"
    assert cur == g0, f"{name}: did not return at t={period}"
    print(f"[OK] {name}: bbox={w}x{h}, pop={len(g0)}, exact true period={period}")


def check_gun(name: str, rle: str, period: int, expected_dpop: int) -> None:
    g0 = parse_rle(rle)
    w, h = bbox(g0)
    cur = g0
    # Run 2 periods to warm up, then check 5 consecutive periods
    for _ in range(2 * period):
        cur = step(cur)
    snaps = [cur]
    for _ in range(5):
        for _ in range(period):
            cur = step(cur)
        snaps.append(cur)
    pops = [len(s) for s in snaps]
    diffs = [pops[i + 1] - pops[i] for i in range(len(pops) - 1)]
    assert all(d == expected_dpop for d in diffs), f"{name}: bad dpop {diffs}"
    # Verify core (intersection of snaps[0]..snaps[-1] bounding box) repeats at exact period
    # Also verify no proper divisor has constant glider emission matching period
    base = snaps[0]
    core_box = {
        c
        for c in base
        if min(x for x, _ in g0) - 10 <= c[0] <= max(x for x, _ in g0) + 10
        and min(y for _, y in g0) - 10 <= c[1] <= max(y for _, y in g0) + 10
    }
    test = base
    for t in range(1, period):
        test = step(test)
        sub = {
            c
            for c in test
            if min(x for x, _ in g0) - 10 <= c[0] <= max(x for x, _ in g0) + 10
            and min(y for _, y in g0) - 10 <= c[1] <= max(y for _, y in g0) + 10
        }
        assert sub != core_box, f"{name}: core returned early at subperiod {t}"
    test = step(test)
    sub = {
        c
        for c in test
        if min(x for x, _ in g0) - 10 <= c[0] <= max(x for x, _ in g0) + 10
        and min(y for _, y in g0) - 10 <= c[1] <= max(y for _, y in g0) + 10
    }
    assert sub == core_box, f"{name}: core did not return at t={period}"
    print(f"[OK] {name}: bbox={w}x{h}, pop={len(g0)}, true period={period}, dpop={diffs}")


def check_gun_glider_stripped(name: str, rle: str, period: int, expected_gliders_per_p: int) -> None:
    g0 = parse_rle(rle)
    w, h = bbox(g0)

    def strip_gliders(s: set[Cell]) -> tuple[set[Cell], int]:
        core: set[Cell] = set()
        ng = 0
        for c in components(s):
            if d4_canonical(c) in GLIDER_PHASES:
                ng += 1
            else:
                core |= c
        return core, ng

    cur = g0
    cores = []
    gcounts = []
    for _ in range(13):
        core, ng = strip_gliders(cur)
        cores.append(core)
        gcounts.append(ng)
        for _ in range(period):
            cur = step(cur)
    diffs = [gcounts[i + 1] - gcounts[i] for i in range(1, len(gcounts) - 1)]
    assert all(d == expected_gliders_per_p for d in diffs), f"{name}: glider diffs {diffs}"
    assert all(c == cores[1] for c in cores[1:]), f"{name}: core not periodic at p={period}"
    # Verify no subperiod 1..period-1
    cur = g0
    for _ in range(period):
        cur = step(cur)
    ref_core, _ = strip_gliders(cur)
    for t in range(1, period):
        cur = step(cur)
        ct, _ = strip_gliders(cur)
        assert ct != ref_core, f"{name}: core repeated at subperiod {t} < {period}"
    print(
        f"[OK] {name}: bbox={w}x{h}, pop={len(g0)}, true period={period}, "
        f"gliders/period={expected_gliders_per_p} (verified 12 periods)"
    )


if __name__ == "__main__":
    check_conduit(
        "C008 (Herschel -> Pi + Glider)",
        "2o10bo$bo10b3o$bobo8bobo$2b2o10bo$$$$$$$8bo$7bobo$8b2o!",
        target_tick=32,
        expected_signal_name="Pi",
        expected_gliders=1,
        expected_ash=0,
    )
    check_conduit(
        "C055 (Century -> Century)",
        "4b2o$2b3o$3bo4bo$7bobo$8bo$$$bo$obo$bo!",
        target_tick=16,
        expected_signal_name="Century",
        expected_gliders=0,
        expected_ash=0,
    )
    check_conduit(
        "C031 (Pi -> Pi)",
        "bo$b3o$4bo$3b2o$$$$$$2o3b3o$2o3bobo$5bobo5b2o$13bobo$15bo$15b2o!",
        target_tick=17,
        expected_signal_name="Pi",
        expected_gliders=0,
        expected_ash=0,
    )
    check_conduit(
        "C013 (R -> R)",
        "8b2o$7bobo$2o6bo$bo$bobo$2b2o$$12b2o$11b2o$12bo$$$$$10b2o$10b2o!",
        target_tick=25,
        expected_signal_name="R",
        expected_gliders=0,
        expected_ash=0,
    )
    check_conduit(
        "R2HG (R -> Herschel + Glider + Block)",
        "3b2o$2b2o$3bo$$$6b2o$6bo$bo5b3o$obo6bo$bo!",
        target_tick=48,
        expected_signal_name="Herschel",
        expected_gliders=1,
        expected_ash=1,
    )
    check_oscillator(
        "SAT protruding p5 domino sparker (Fumarole on 2 tubs)",
        "4b2o$2bo4bo$2bo4bo$2bo4bo$3bo2bo$bobo2bobo$obo4bobo$bo6bo!",
        period=5,
    )
    check_oscillator(
        "SAT protruding p6 dot sparker (15x11 D2_v)",
        "7bo$5bo3bo$2bo2bo3bo2bo$bob4ob4obo$bo5bo5bo$2obobobobobob2o$2bob7obo$2bo9bo$b2ob7ob2o$o2b2o2bo2b2o2bo$2o11b2o!",
        period=6,
    )
    check_oscillator(
        "Eater1-QBS (p30)",
        "2o$bo$bobo9bo$2b2o9bobo$14bobo$14bo2bo$14bobo$13bobo4b2o$13bo6bobo$22bo$22b2o!",
        period=30,
    )
    check_gun(
        "38x9 Eater-stabilized Gosper-type gun (p30)",
        "2o22bo$bo22b2o$bobo9bo5b2o4b2o$2b2o9bobo3b2o4b3o$14bobo2b2o4b2o$14bo2bo6b2o8b2o$14bobo7bo9bobo$13bobo20bo$13bo22b2o!",
        period=30,
        expected_dpop=5,
    )
    check_gun_glider_stripped(
        "45x21 Twin-hassler spark-synthesis gun (p22)",
        "18b2o$19bo$19bobo13b3o$20b2o3bo8bo3bo$24bob2o6bo4bo$23bo4bo6b2obo$24bo3bo8bo3b2o$25b3o13bobo$43bo$43b2o$$2o$bo7bo$bobo14b2o$2b2o12b2o2bo$6b3o7b2ob2o$6b2ob2o7b3o$6bo2b2o12b2o$7b2o14bobo$17bo7bo$25b2o!",
        period=22,
        expected_gliders_per_p=1,
    )
