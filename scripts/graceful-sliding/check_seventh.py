# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check the seventh-spoke proof, including the small residue tables.

The residue calculation applies to every N >= 14. The second
test constructs slide paths, checking each intermediate tree.
"""

import argparse
from collections import Counter
from itertools import combinations
from random import Random

from check_sixth import sample, shift
from check_unit_leaf import component, direct, first_split, graph, perform


ALL = set(range(7))
SKIP = {2, 4, 5, 6}  # forbidden at label 0


def parts(s):
    for k in range(2, len(s)):
        for w in combinations(sorted(s), k):
            yield set(w)


def options(n, h, groups):
    """Unordered pairs of colors, with 0 in the last group."""
    name = {x: i for i, g in enumerate(groups) for x in g}
    assert name.keys() == ALL
    return {tuple(sorted((name[i % 7] if i else len(groups) - 1,
                          name[(i + h) % 7])))
            for i in range(n - h + 1)}


def upper(n, groups):
    # Long positions must be internal, except possibly the
    # one length moving from WC to WB.
    exceptional = 0
    for j in range(1, 7):
        pairs = options(n, n - j, groups)
        if any(x == y for x, y in pairs):
            continue
        if len(groups) != 3 or not {(0, 1), (1, 2)} <= pairs:
            return False
        exceptional += 1
    return exceptional <= 1


def word(s):
    return "".join(map(str, sorted(s))) or "-"


def residue_tests(verbose):
    count = Counter()
    for r in range(1, 7):
        n = 14 + r
        for b in parts(ALL - {r}):
            if 0 not in b:
                continue
            a = min(b - {0})
            gap = min((r - y) % 7 for y in b)
            if gap >= a or max(b) > 7 - a:
                continue
            c = ALL - b
            if not upper(n, (b, c)):
                continue
            count["branches"] += 1
            eligible = {y for y in c if {y - 1, y + 1} <= c}
            if len(eligible) >= 2:
                assert b == {0, 2} and r in {1, 3}
                assert eligible == {4, 5}
            else:
                assert eligible <= {5}
            # There may also be a unit contact at 0 from label 1.
            assert 2 not in c or 3 in b

            for w in parts(c - {r}):
                left = c - w
                if not upper(n, (b, w, left)):
                    continue
                count["transfers"] += 1
                if verbose:
                    print(r, word(b), word(w), word(left))
                assert not any({y - 1, y + 1} <= left for y in left)

                def color(x):
                    return 0 if x in b else 1 if x in w else 2

                # A unit edge inside W.
                if any(i + 1 in w for i in w):
                    assert 1 not in w
                    adj = {i: {color(i - 1), color(i + 1)} for i in w}
                    assert all(t != {1} for t in adj.values())
                    # B contacts miss U, C' contacts belong to U.
                    mixed = any(0 in t and 2 in t for t in adj.values())
                    assert mixed or len(w) == 2

                # A transfer by the unit edge itself.
                if not all(
                        any(x == y for x, y in options(n, n - j, (b, w, left)))
                        for j in range(1, 7)):
                    continue
                contacts = {i for i in range(1, n) if i % 7 in w
                            and any(j and j % 7 in b for j in (i - 1, i + 1))}
                if not contacts:
                    continue
                count["unit"] += 1
                assert any(all(i in contacts for i in range(y, n + 1, 7))
                           for y in w)
                for h in range(1, n):
                    if h % 7 == 0:
                        continue
                    pairs = {tuple(sorted((color(i % 7), color((i + h) % 7))))
                             for i in range(1, n + 1 - h)}
                    assert (1, 1) not in pairs or (1, 2) in pairs
    return count

def side(t, d=7):
    return set(range(1, len(t) + 1)) - component(graph(t, d), 0)


def cross(a, b, h):
    for x in sorted(a):
        for y in (x - h, x + h):
            if y in b and (min(x, y) or h not in SKIP):
                yield x, y


def finish(t):
    b = side(t)
    return next(cross(b, set(range(1, len(t) + 1)) - b, 7), None)


def apply(t, moves):
    for t in perform(t, moves):
        assert all(t[h - 1] for h in SKIP)
    return t


def reduce_branch(t, b, stats):
    a = min(b)
    g = len(t) - max(b)
    last = max(x % 7 for x in b)
    if a <= g or last > 7 - a:
        stats["translation"] += 1
        return [shift(t, b, a if a <= g else last - 7)]
    if t[0] not in b:
        return None

    # Try each unit attachment, including immediate exits.
    u = side(t, 1)
    assert u < b
    for v in sorted(u):
        for j in (v - 1, v + 1):
            if j in u:
                continue
            if j not in b:
                stats["unit out"] += 1
                return [(v, j)]
            temp = apply(t, [(v, j)])
            for h, x in enumerate(temp, 1):
                if h > 1 and x in b:
                    part = side(temp, h)
                    if (x - 1 in part) != (x + h - 1 in part):
                        stats["unit preparation"] += 1
                        return [(v, j), (x - 1, x + h - 1)]
    raise AssertionError("No move to the left")


def after_growth(t, old, h, stats):
    """Here the seventh spoke still cannot slide after a transfer."""
    n = len(t)
    whole = set(range(n + 1))
    b = side(t)
    w = b - old
    left = whole - b
    if h == 1:
        stats["transfer by unit"] += 1
        assert side(t, 1) == w
        # Separate two unit contacts to the old branch.
        adj = graph(t, 1)
        anchors = list(cross(w, old, 1))
        for z in sorted(w):
            for p in adj[z]:
                if p not in w:
                    continue
                d = abs(z - p)
                half = component(adj, z, p)
                if not any(q in half for q, _ in anchors):
                    continue
                if not any(q not in half for q, _ in anchors):
                    continue
                for u, v in cross(w, left - {0}, d):
                    pair = next(e for e in anchors if (e[0] in half)
                                != (u in half))
                    return [pair, (u, v)]
        raise AssertionError("No separation of unit contacts")
    u = side(t, 1)
    if t[0] in w:
        stats["unit carried"] += 1
        return [next(cross(u, left, 1))]
    stats["unit left"] += 1
    assert u < left
    if pair := next(cross(u, b, 1), None):
        return [pair]
    assert u == {1}
    return turn(t, 1, 1, 2)


def turn(t, d, x, w):
    """Use the first edge from w to the other neighbor of x."""
    h, part = first_split(graph(t, d), w, 2 * x - w)
    u = side(t, d)
    z = next(v for v in (x - h, x + h)
             if 0 <= v <= len(t) and v not in u and (v or h not in SKIP))
    a = w if z in part else 2 * x - w
    return [(x, a), (x, z)]


def separate(t, u):
    """Find a nonperiod on the subtree spanning outside neighbors."""
    n = len(t)
    adj = graph(t, 1)
    a = set(range(n + 1)) - u
    w = {x - 1 if x % 7 in (1, 4) else x + 1: x for x in u}
    # The neighbor above 5 works also when 5 is isolated.
    assert len(w) == len(u)
    for d, z in enumerate(t, 1):
        if d == 1 or z in u:
            continue
        half = component(adj, z, z + d)
        if not (half & w.keys() and w.keys() - half):
            continue
        for p, q in cross(u, a, d):
            r = next(v for v in w if (v in half) != (q in half))
            return [(r, w[r]), (p, q)]
    raise AssertionError("No nonperiod")


def force_pair(t, h, x, y):
    """Try the two outside neighbors using both leaf configurations."""
    n = len(t)
    for p, q in ((x, y), (y, x)):
        a = 2 * p - q
        for v in (q - h, q + h):
            if not (0 <= v <= n) or v == a or (not v and h in SKIP):
                continue
            steps = [(x, y), (q, v)]
            temp = apply(t, steps)
            if finish(temp) or side(temp) != side(t):
                return steps
            d, _ = first_split(graph(temp, 1), a, v)
            if d <= max(p, n - p):
                return steps + turn(temp, 1, p, a)
    raise AssertionError("No exit from the pair")


def outside(t, b, stats, pair=None):
    n = len(t)
    u = side(t, 1)
    if edge := next(cross(u, b, 1), None):
        stats["unit in"] += 1
        return [edge], None
    if not n % 2 and {j % 7 for j in b} == {0, 2}:
        stats["third"] += 1
        v = side(t, 3)
        if edge := next(cross(v, b, 3), None):
            return [edge], None
        assert all(3 <= z <= n - 3 and abs(2 * z - n) >= 3 for z in v)
        adj = graph(t, 3)
        other = set(range(1, n + 1)) - v
        if step := direct(adj, other, v, step=3):
            stats["third shrink"] += 1
            return step[1:], None
        z = min(v)
        stats["third turn"] += 1
        return turn(t, 3, z, z + 3 if 2 * z < n else z - 3), None
    if len(u) > 1:
        stats["separate"] += 1
        return separate(t, u), None
    x, = u
    if pair is None:
        for w in (x - 1, x + 1):
            h, _ = first_split(graph(t, 1), w, 2 * x - w)
            if h <= max(x, n - x):
                stats["unit turn"] += 1
                return turn(t, 1, x, w), (h, x)
        raise AssertionError("No first edge")
    h, y = pair
    assert abs(x - y) == 1 and n % 2
    stats["pair"] += 1
    return force_pair(t, h, x, y), None


def route(t, stats):
    count = 0
    pair = None
    while not (edge := finish(t)):
        b = side(t)
        before = t
        if moves := reduce_branch(t, b, stats):
            assert pair is None
            t = apply(t, moves)
            assert finish(t) or side(t) <= b
        else:
            moves, pair = outside(t, b, stats, pair)
            for i, (x, y) in enumerate(moves):
                if i and (e := next(cross(side(t, 1), b, 1), None)):
                    x, y = e
                    moves = moves[:i] + [e]
                t = apply(t, [(x, y)])
                if finish(t):
                    break
                if b != side(t):
                    assert b < side(t)
                    extra = after_growth(t, b, abs(x - y), stats)
                    t = apply(t, extra)
                    count += len(extra)
                    assert finish(t)
                    break
        assert t != before
        count += len(moves)
        assert count < 12 * len(t) ** 2
    t = apply(t, [edge])
    for d in (1, 3):
        if t[d - 1]:
            continue
        u = side(t, d)
        e = next(cross(u, set(range(1, len(t) + 1)) - u, d))
        t = apply(t, [e])
        count += 1
    assert min(t[:7]) > 0
    return count + 1

def starts(n, args, rng):
    for m in range(1, 128, 2):
        if m >> (n % 7) & 1:
            continue
        b = {i for i in range(1, n + 1) if m >> (i % 7) & 1}
        options = {
            d: [(i, i + d) for i in range(int(d < 7), n - d + 1)
                if (i in b) == (i + d in b)]
            for d in range(1, n + 1)}
        options[7] = [(0, 7)]
        if not all(options.values()):
            continue
        if n <= args.exhaustive:
            def visit(h, labels):
                if h == 0:
                    yield ()
                    return
                for x, y in options[h]:
                    i, j = labels[x], labels[y]
                    if i != j:
                        block = labels.replace(bytes([i]), bytes([j]))
                        for rest in visit(h - 1, block):
                            yield (*rest, x)

            yield from visit(n, bytes(range(n + 1)))
            continue
        for _ in range(args.samples):
            tree = sample(n, options, rng)
            if tree is None:
                break
            yield tree


def check(args):
    rng = Random(args.seed)
    stats = Counter()
    total = count = longest = 0
    for n in range(14, args.max_n + 1):
        for tree in starts(n, args, rng):
            assert not finish(tree)
            total += 1
            count += n <= args.exhaustive
            try:
                longest = max(longest, route(tree, stats))
            except Exception:
                print("failed", n, tree, side(tree))
                raise
        if args.verbose:
            print(n, total, longest, dict(stats), flush=True)
    print(f"exhaustive={count} sampled={total - count} bound={longest}")
    print(dict(stats))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=30)
    parser.add_argument("--exhaustive", type=int, default=15)
    parser.add_argument("--samples", type=int, default=10)
    parser.add_argument("--seed", type=int, default=7)
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    print(dict(residue_tests(args.verbose)))
    check(args)
