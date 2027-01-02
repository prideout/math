#!/usr/bin/env -S uv run --no-project
"""Order-preserving histories for workbook/graceful-histories.md."""

from itertools import product
from math import inf

from check_gaps import cut_data


def first_threshold(edges, p, t, *, one_gap=False):
    """Minimum threshold for the second family (1 for an extreme)."""
    m = len(edges)
    if p in (0, m):
        return 1
    cuts = {g: k-1 for g, k, bad, *_ in cut_data(edges) if not bad}
    if not any(g-p-1 == d for g, d in cuts.items()):
        p = m-p
        cuts = {m+1-g: d for g, d in cuts.items()}

    # next_gap[i] is the first working gap at or beyond i.
    next_gap = [3*m+3] * (2*m+3)
    for i in range(m, p, -1):
        next_gap[i] = i if cuts.get(i) == i-p-1 else next_gap[i+1]
    f = next_gap[p+1]
    best = inf
    for h, d in cuts.items():
        if not p < h <= m:
            continue
        g = next_gap[max(h, p+d+1, h+d-t+1)]
        if g > m or g >= h+d+t:
            continue
        if g <= h+d or (not one_gap and f <= h and f <= p+d+1):
            best = min(best, 1 + max(d, g-h))
    return best


def orders(m):
    for pos in product(*(range(m+1-d) for d in range(1, m+1))):
        edges = tuple((x, x+d) for d, x in enumerate(pos, 1))
        seen = {0}
        for _ in range(m):
            for x, y in edges:
                if x in seen or y in seen:
                    seen.update((x, y))
        if len(seen) == m+1:
            yield edges


def single(edges, p):
    """Try every insertion and recompute all edge lengths from scratch."""
    m = len(edges)
    for g in range(m+2):
        rank = [i + (i >= g) for i in range(m+1)]
        new = [(rank[x], rank[y]) for x, y in edges]
        new.append((min(g, rank[p]), max(g, rank[p])))
        if sorted(y-x for x, y in new) == list(range(1, m+2)):
            yield tuple(sorted(new)), rank[p], g


def family(edges, p, t):
    states = {(edges, p, ())}
    for _ in range(t):
        following = set()
        for old, x, kids in states:
            for new, y, g in single(old, x):
                children = [k + (k >= g) for k in kids]
                children.append(g)
                following.add((new, y, tuple(sorted(children))))
        states = following
    for new, _, kids in states:
        for u in kids:
            yield new, u


def direct(edges, p, t):
    """All possible second parents together with their next thresholds."""
    for new, u in family(edges, p, t):
        steps = [abs(g-y) for _, y, g in single(new, u)]
        if steps:
            assert len(steps) == 1
            yield new, u, steps[0]


def check():
    examples = [(((1, 2), (1, 3), (3, 6), (0, 4), (0, 5),
                  (1, 7), (0, 7)), 1, 2)]
    for ed, p, t in examples:
        assert first_threshold(ed, p, t) == 4
        assert first_threshold(ed, p, t, one_gap=True) == inf
        reflected = tuple((7-b, 7-a) for a, b in ed)
        assert first_threshold(reflected, 7-p, t) == 4

    cases = [(ed, p, t) for m in range(2, 6) for ed in orders(m)
             for p in range(1, m) for t in range(1, 4)]
    seen = set()
    for ed, p, t in cases + examples:
        choices = list(direct(ed, p, t))
        target = min((k for _, _, k in choices), default=inf)
        assert target == first_threshold(ed, p, t)
        for new, u, k in choices:
            if (new, u) in seen:
                continue
            seen.add((new, u))
            for s in {1, max(1, k-1), k, k+1}:
                got = {r for _, _, r in direct(new, u, s)}
                assert got == set(range(k, k + (s-k)//2 + 1))
    print(f"Checked {len(cases)+len(examples)} first families and "
          f"{len(seen)} continuations")


if __name__ == "__main__":
    check()
