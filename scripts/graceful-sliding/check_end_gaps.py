# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Test the two end gaps on periodic binary words.

Take all blocks of least period p and length p+l with a run 10^l.
Use each as both end blocks, also trying one more full period.
Vary the overlap, including the case of no overlap, and try both
letters in a one-letter gap. Also try global words at every phase.

Work directly with pairs. At a vertex of a prescribed path the two
incident lengths must differ. Discard every nonterminal with fewer
than two incident lengths. Contract equal-residue pairs and test Hall
on possible first changes of residue for subsets of the slots.
"""

import argparse
from collections import Counter


def periods(w):
    return [h for h in range(1, len(w)) if w[h:] == w[:-h]]


def test(w, p, l, counts):
    n = len(w)
    ds = periods(w)
    f = ds[0]
    if n - f < p + l:
        return
    split = 2 * f > n - p
    a = w.find("1" + "0" * l)
    assert a >= 0 and a < p and p <= f
    if split and a + l >= f:
        return

    def color(x):
        return (x - f if split and x >= f else x) % p

    slots = range(a + 1, a + l + 1)
    pairs = [(x, x + h) for h in ds for x in range(n - h)]
    adj = [set() for _ in w]
    for x, y in pairs:
        adj[x].add(y - x)
        adj[y].add(y - x)
    live = {x for x in range(n) if len(adj[x]) >= 2 or x in slots}
    copies = {x for v in range(n) if w.startswith("1" + "0" * l, v)
              and "1" in w[v + l + 1:] for x in range(v, v + l + 1)}
    a0 = w.index("1")
    b0 = w[::-1].index("1")
    t = min(a0, b0)
    marked = set()
    other = set()
    changes = []
    part = [1 << i for i in range(n)]
    for x, y in pairs:
        h = y - x
        if n - h < p:
            if x in copies or y in copies:
                marked.add(h)
            if n - h > t:
                other.add(h)
        if x not in live or y not in live:
            continue
        if color(x) == color(y):
            if part[x] != part[y]:
                joined = part[x] | part[y]
                for z in range(n):
                    if joined >> z & 1:
                        part[z] = joined
            continue
        assert n - h < p
        changes.append((x, y))
    assert len(marked) <= (p - 1 + l) // (l + 1) + 1
    assert len(other) <= (p - 1) // (1 + max(a0, b0))
    assert len({color(x) for x in slots}) == l
    menus = []
    for x in slots:
        menu = 0
        for i, j in changes:
            if part[x] & ((1 << i) | (1 << j)):
                menu |= 1 << (n - (j - i))
        menus.append(menu)

    counts["cases"] += 1
    if not min(menus):
        return
    # Find the maximum q <= l for which all subsets pass Hall.
    q = l
    unions = [0]
    for menu in menus:
        unions += [mask | menu for mask in unions]
    for mask, lengths in enumerate(unions):
        size = mask.bit_count()
        if size > lengths.bit_count():
            q = min(q, size - 1)

    counts["tested"] += 1
    counts["q>=2"] += q >= 2
    counts["overlap"] += split and 2 * f < n
    counts["gap"] += 2 * f > n
    if q > len(marked):
        counts["sum"] += 1
        assert a0 + b0 >= l - len(marked)
    if q > len(other):
        counts["min"] += 1
        assert 2 * t >= l + q - 1 - 2 * len(other)
        counts["tight"] += 2 * t == l + q - 1 - 2 * len(other)


def words(p, l, r):
    # The first copy of 10^l in the first p positions suffices.
    doubled = r * 2
    if "1" + "0" * l not in doubled:
        return
    b = doubled[:p + l]
    if periods(b)[0] != p:
        return
    for edge in (b, r + b):
        for k in range(p):
            if edge[len(edge) - k:] == edge[:k]:
                yield edge + edge[k:]
        yield edge + "0" + edge
        yield edge + "1" + edge
    for k in range(p):
        yield (r * 4)[:3 * p + k]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-p", type=int, default=10)
    opts = parser.parse_args()
    counts = Counter()
    for p in range(4, opts.max_p + 1):
        for i in range(1, 1 << p):
            r = f"{i:0{p}b}"
            for l in range(3, p):
                for w in words(p, l, r):
                    test(w, p, l, counts)
    print(dict(counts))


if __name__ == "__main__":
    main()
