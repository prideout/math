# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check both noncubical terminal classes and paths to a staircase.

Offsets h = N - d start at zero. Every noncentral edge has the two
positions x and h - x. We list just the depths below floor(h / 2).
The checks use the original labels, including when N is even.
"""

from collections import Counter
from itertools import product


SMALL = {
    7: 0, 9: 3, 10: 0, 13: 5, 15: 4, 17: 6, 19: 1, 21: 8,
    23: 4, 25: 11, 27: 2, 29: 5, 31: 3, 33: 13, 35: 9, 37: 14,
    39: 13, 43: 16, 45: 21, 48: 21, 49: 15, 51: 12, 53: 17, 55: 22,
}
BLOCK = {
    23: 0, 29: 3, 33: 11, 35: 5, 37: 13, 38: 13, 41: 19, 43: 16,
    45: 20, 47: 16, 49: 22, 51: 17, 53: 25, 55: 18, 57: 19,
    59: 20, 61: 27, 63: 21, 65: 28, 67: 27, 71: 29, 73: 35,
    76: 33, 77: 32, 79: 37, 83: 36,
}


def positions(n, depths):
    return [depths.get(h, h // 2) for h in range(n)]


def forest(tree, keep):
    """Return component labels, or None for a cycle."""
    n = len(tree)
    labels = list(range(n + 1))
    for h in keep:
        x = tree[h]
        assert 0 <= x <= h
        a, b = labels[x], labels[x + n - h]
        if a == b:
            return None
        labels = [a if c == b else c for c in labels]
    return labels


def cuts(tree):
    """Check all strictly deeper slides by deleting one edge."""
    n = len(tree)
    for h, x in enumerate(tree):
        x, y = sorted((x, h - x))
        if y - x <= 1:
            continue
        labels = forest(tree, set(range(n)) - {h})
        assert len(set(labels)) == 2
        for p in range(x + 1, y):
            assert labels[p] == labels[p + n - h], (tree, h, p)


def classes(valid):
    todo = set(valid)
    while todo:
        start = todo.pop()
        queue = [start]
        for v in queue:
            for i in range(len(v)):
                w = v[:i] + (1 - v[i],) + v[i+1:]
                if w in todo:
                    todo.remove(w)
                    queue.append(w)
        yield set(queue)


def check(n, depths, special, moves):
    tree = positions(n, depths)
    central = {h for h, x in enumerate(tree) if h == 2 * x}
    fixed = forest(tree, central)
    free = set(range(n)) - central - set(special)
    s = len(central) - n % 2
    assert len(free) == s - 1
    for h in free:
        x = tree[h]
        # After contracting the central edges, the reflected edge
        # has the same ends in reverse order, even in a cut test.
        assert fixed[x] == fixed[n - x]
        assert fixed[x + n - h] == fixed[h - x]

    valid = {}
    for bits in product(range(2), repeat=5):
        t = tree.copy()
        for h, bit in zip(special, bits, strict=True):
            if bit:
                t[h] = h - t[h]
        if forest(t, range(n)) is not None:
            cuts(t)
            valid[bits] = t
    first, second = classes(valid)
    assert {tuple(1 - b for b in v) for v in first} == second
    for part in (first, second):
        assert Counter(map(sum, part)) == {2: 3, 3: 3}

    # Either class can use this path, by reflection and the free bits.
    t = valid[0, 0, 0, 1, 1].copy()
    for step in [None, *moves]:
        if step is not None:
            h, x = step
            assert x != t[h]
            t[h] = x
        assert forest(t, range(n)) is not None
        if n == 95:
            assert all(x <= 47 and h - x <= 47 for h, x in enumerate(t))
    assert all(abs(h - 2 * x) <= 1 for h, x in enumerate(t))
    print(f"N={n} classes=2 size=3*2^{s} slides={len(moves)}")


def main():
    short = [
        39, 23, 51, 35, 53, 48, 37, 19, 33, 9, 29, 17,
        27, 55, 45, 49, 43, 31, 25, 21, 13, 10, 15, 7,
    ]
    check(56, SMALL, (11, 13, 47, 45, 29),
          [(33, 24)] + [(h, (h + (h != 9)) // 2) for h in short])
    order = [
        45, 41, 77, 23, 53, 29, 59, 35, 55, 65, 43, 33, 51,
        63, 76, 61, 38, 47, 37, 49, 57, 79, 67, 71, 73, 83,
    ]
    check(95, BLOCK, (39, 41, 75, 73, 57),
          [(33, 1)] + [(h, h // 2) for h in order])


if __name__ == "__main__":
    main()
