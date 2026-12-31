# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Derive the ten states for isolated trees in the band of width three.

Compute the possible transitions on four consecutive pairs of labels.
The two boundaries use three pairs each. The last test enumerates actual
trees, without a boundary decomposition or a parity assumption.
"""

import argparse
from collections import defaultdict
from itertools import product


def partitions(blocks, w=()):
    if len(w) == 6:
        if max(w) + 1 == blocks:
            yield w
        return
    for c in range(min(blocks, 2 + max(w, default=-1))):
        yield from partitions(blocks, w + (c,))


def links(w, start=0):
    # Use a star within each block.
    return tuple(
        (w.index(x) + start, i + start)
        for i, x in enumerate(w)
        if w.index(x) != i
    )


def forest(size, edges, first=0, count=6):
    w = bytes(range(size))
    for u, v in edges:
        if w[u] == w[v]:
            return None
        w = w.replace(bytes([w[u]]), bytes([w[v]]))
    part = w[first : first + count]
    if set(part) != set(w):
        return None
    order = list(dict.fromkeys(part))
    return tuple(order.index(x) for x in part)


def options(first=False, last=False):
    # Layer j-1 has left and right labels b,b+1. Layer j uses b+2,b+3.
    # At the last step the two labels of j+1 are those of j in reverse.
    b = 0 if first else 2
    x, y = (5, 4) if last else (b + 4, b + 5)
    a = {-1: (b, b + 3), 1: (b + 2, b + 1)}
    if not first:
        a.update({-3: (0, y), 3: (x, 1)})
    c = {-2: (b, y), 0: (b + 2, b + 3), 2: (x, b + 1)}
    return a, c


def isolated(size, fixed, a, b):
    # Include the central choice among possible slides as well.
    works = {
        (x, y)
        for x, y in product(a, b)
        if forest(size, fixed + (a[x], b[y]), count=size)
    }
    for x, y in works:
        if all((u == x) == (v == y) for u, v in works):
            yield (x, y), (a[x], b[y])


def states():
    left = list(partitions(3))
    right = list(partitions(4))
    source, sink, edges = set(), set(), set()
    for s in right:
        fixed = ((0, 1),) + links(s)
        for label, pair in isolated(6, fixed, *options(first=True)):
            p = forest(6, ((0, 1),) + pair)
            source.add(((p, s), label))
    for p in left:
        for label, pair in isolated(6, links(p), *options(last=True)):
            s = forest(6, pair)
            sink.add(((p, s), label))
    for p, t in product(left, right):
        pre, post = links(p), links(t, 2)
        for label, pair in isolated(8, pre + post, *options()):
            q = forest(8, pre + pair, first=2)
            s = forest(8, post + pair)
            if q and s:
                edges.add(((p, s), (q, t), label))

    def reach(initial, arcs):
        adj = defaultdict(list)
        for u, v in arcs:
            adj[u].append(v)
        work = [u for u, _ in initial]
        seen = set(work)
        for u in work:
            for v in adj[u]:
                if v not in seen:
                    seen.add(v)
                    work.append(v)
        return seen

    good = reach(source, ((u, v) for u, v, _ in edges))
    good &= reach(sink, ((v, u) for u, v, _ in edges))
    return (
        {(u, a) for u, a in source if u in good},
        {(u, a) for u, a in sink if u in good},
        {(u, v, a) for u, v, a in edges if u in good and v in good},
    )


def predicted():
    words = [
        ("000120", "012113"),
        ("012000", "011213"),
        ("011120", "012322"),
        ("001200", "012232"),
        ("012220", "012131"),
    ]

    def state(i, sign):
        def read(w):
            if sign < 0:
                w = [w[j ^ 1] for j in range(6)]
            first = list(dict.fromkeys(w))
            return tuple(first.index(x) for x in w)

        return tuple(map(read, words[i]))

    source, sink, edges = set(), set(), set()
    for s in (-1, 1):
        source.add((state(0, s), (s, -2 * s)))
        sink.add((state(3, s), (-s, 2 * s)))
        for i in range(5):
            edges.add((state(i, s), state((i + 1) % 5, s), (3 * s, -2 * s)))
        edges.add((state(3, s), state(2, -s), (-s, 2 * s)))
    return source, sink, edges


def direct(n):
    # When a new edge joins two components, test all pairs whose
    # unique paths now exist. They must never use their own length
    # unless they are the chosen pair of that length.
    def count(d, w, paths):
        if not d:
            return 1
        ans = 0
        lo, hi = max(0, (n - d - 2) // 2), min(n - d, (n - d + 3) // 2)
        for p in range(lo, hi + 1):
            a, b = w[p], w[p + d]
            if a == b:
                continue
            cross = paths[p] ^ paths[p + d] ^ (1 << d)
            if any(
                (paths[i] ^ paths[j] ^ cross) >> abs(i - j) & 1
                for i in range(n + 1)
                if w[i] == a
                for j in range(max(0, n - i - 3), min(n, n - i + 3) + 1)
                if w[j] == b and (i, j) != (p, p + d)
            ):
                continue
            new = [x ^ (cross if c == b else 0) for x, c in zip(paths, w)]
            ans += count(d - 1, w.replace(bytes([b]), bytes([a])), new)
        return ans

    return count(n, bytes(range(n + 1)), [0] * (n + 1))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--direct", type=int, default=15, metavar="N")
    args = parser.parse_args()
    result = states()
    assert result == predicted()
    print("Verified 10 states and 12 transitions")
    counts = defaultdict(int)
    for n in range(2, args.direct + 1):
        counts[n] = counts[n - 4] + counts[n - 10] + 2 * (n == 11)
        value = direct(n)
        assert value == counts[n], (n, value, counts[n])
        if value:
            print(f"N={n}: {value}")

