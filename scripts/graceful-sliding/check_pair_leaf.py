# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Replay the two-label exchanges from the graceful sliding workbook."""

import argparse
from collections import Counter

from check_middle import pieces
from check_unit_leaf import first_split, perform, trees


def pairs(n, d):
    return ((j, j + d) for j in range(n + 1 - d))


def exchange(tree, b, y):
    """Try a cut on the path between the two unit neighbors of y."""
    n = len(tree)
    h = abs(y - b)
    adj, side = pieces(tree)
    assert side == {b, y}
    t, u = y - 1, y + 1
    v = t
    while v != u:
        d, part = first_split(adj, v, u)
        v = next(i for i in adj[v] & part if abs(i - v) == d)
        contact = next((i for i in (b - d, b + d) if 0 <= i <= n), None)
        if contact is None:
            continue
        for i, j in pairs(n, h):
            if i in side or j in side or (i in part) == (j in part):
                continue
            anchor = t if contact in part else u
            return [(y, anchor), (b, contact), (i, j)]
    return None


def initial_step(tree, b, y):
    """Either use the cut directly or shift an incident edge by h."""
    moves = exchange(tree, b, y)
    if moves:
        return list(perform(tree, moves))

    n = len(tree)
    adj, side = pieces(tree)
    h = y - b
    z = y + h
    for i in (y - 1, y + 1):
        j = 2 * y - i
        d, part = first_split(adj, i, j)
        v = next(x for x in adj[i] & part if abs(i - x) == d)
        if i + h > n:
            continue
        if v == z:
            continue
        shift = h if v < i else -h
        a, c = i + shift, v + shift
        assert 0 <= c <= n and not side & {a, c}
        assert a not in part and c in part
        changed, = perform(tree, [(a, c)])
        moves = exchange(changed, b, y)
        assert moves is not None
        return [changed, *perform(changed, moves)]
    return None


def walk(tree, b, y, stats):
    """Make y a unit leaf, assuming an extension of the pair is in range."""
    n = len(tree)
    if b > y:
        def reflect(t):
            return tuple(n - i - p for i, p in enumerate(t, 1))

        seq = walk(reflect(tree), n - b, n - y, stats)
        return [reflect(t) for t in seq]

    h = y - b
    if b >= h:
        stats["direct"] += 1
        return list(perform(tree, [(y, y + 1), (b, b - h)]))

    z = y + h
    assert z <= n
    seq = initial_step(tree, b, y)
    if seq:
        stats["shift" if not exchange(tree, b, y) else "early"] += 1
        return seq

    # Test repeated shifts away from z on each side.
    adj, side = pieces(tree)
    for sign in (-1, 1):
        if not 0 <= z + sign <= n:
            continue
        i = y + sign
        d, part = first_split(adj, i, 2 * y - i)
        assert d == h - sign and z in adj[i] & part
        stop = b if sign < 0 else n - z
        for k in range(1, stop):
            a = z + sign * k
            c = y + sign * (k + 1)
            assert a not in part and not side & {a, c}
            if c in part:
                changed, = perform(tree, [(a, c)])
                more = initial_step(changed, b, y)
                assert more is not None
                stats["propagate"] += 1
                return [changed, *more]
    raise AssertionError("the extremes must be on opposite sides")


def examples():
    # The first cut test fails in these examples. The second one
    # has both first edges going to z.
    cases = (
        (1, 6, (0, 5, 10, 7, 1, 3, 8, 5, 2, 2, 4, 3, 0, 0, 0)),
        (2, 8, (1, 9, 4, 5, 9, 2, 7, 3, 4, 0, 1, 3, 6, 3, 4, 0, 1, 1, 0)),
    )
    stats = Counter()
    for b, y, tree in cases:
        assert not exchange(tree, b, y)
        seq = walk(tree, b, y, stats)
        assert 1 <= len(seq) <= 5 and pieces(seq[-1])[1] == {y}
    assert stats == {"shift": 1, "propagate": 1}


def run(n):
    stats = Counter()
    lengths = Counter()
    for tree in trees(n + 1):
        side = pieces(tree)[1]
        if len(side) != 2:
            continue
        b, y = sorted(side)
        if b < y - b and y + (y - b) > n:
            stats["full"] += 1
            continue
        for i, j in [(b, y), (y, b)]:
            seq = walk(tree, i, j, stats)
            assert 1 <= len(seq) <= 5
            assert pieces(seq[-1])[1] == {j}
            lengths[len(seq)] += 1
    print(f"N={n}", dict(stats), dict(lengths), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=10)
    examples()
    for k in range(4, parser.parse_args().max_n + 1):
        run(k)
