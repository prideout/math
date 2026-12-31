# /// script
# requires-python = ">=3.11"
# dependencies = ["python-sat==1.9.dev25"]
# ///

"""Verify the two-tree bridge restriction.

See workbook/graceful-sliding/homology.md.
"""

import argparse
from itertools import combinations
from math import gcd

from pysat.formula import IDPool
from pysat.solvers import Solver

from check_triangles import forests


# A nontrivial progression of q+1 labels, numbered from its outer
# end. Record q, labels of the second tree, and edges within the
# progression. At least one further label of this residue is present.
SHAPES = (
    (1, (0,), ()),
    (2, (1,), ((0, 2),)),
    (3, (2,), ((1, 3), (0, 3))),
    (5, (1,), ((3, 5), (2, 5), (0, 4), (0, 5))),
    (5, (1, 3), ((1, 3), (2, 5), (0, 4), (0, 5))),
)


def exterior(edges, q, tail):
    """Can each cut respect a tail connected to q outside the progression?"""
    for i, j in edges:
        d = j - i
        adjacency = [set() for _ in range(q + tail + 1)]
        pairs = [(a, a + d) for a in range(len(adjacency) - d)]
        for a, b in pairs + edges + [(q, a) for a in range(q + 1, len(adjacency))]:
            if (a, b) != (i, j):
                adjacency[a].add(b)
                adjacency[b].add(a)
        seen = [i]
        for a in seen:
            for b in adjacency[a]:
                if b not in seen:
                    seen.append(b)
        if j in seen:
            return False
    return True


def small():
    # forests(q, q+1) omits only the unit length. It fixes the
    # second-longest edge if present, so also take reflections.
    shapes = {SHAPES[0]}
    for q in range(2, 13):
        for edges, _ in forests(q, q + 1):
            for es in (edges, [(q - b, q - a) for a, b in edges]):
                if not exterior(es, q, 1):
                    continue
                if q > 3 and exterior(es, q, 3):
                    raise ValueError((q, es))
                main = [q]
                for a in main:
                    for i, j in es:
                        if a in (i, j) and i + j - a not in main:
                            main.append(i + j - a)
                other = tuple(i for i in range(q) if i not in main)
                shapes.add((q, other, tuple(es)))
    if shapes != set(SHAPES):
        raise ValueError(shapes)
    print("Progression shapes checked through 12.", flush=True)


def starts():
    """Possible first exception. Signed depth i means i or N+i."""
    for x in (1, 2, -2, -3, 4, -4):
        d = abs(x) + 1
        leaves = [1, -2, -3][:d - 2]
        for q, bs, inside in SHAPES:
            strip = [x + (d if x > 0 else -d) * i for i in range(q + 2)]
            other = {strip[i] for i in bs}
            edges = [(strip[i], strip[j]) for i, j in inside]
            edges.append((strip[-2], strip[-1]))
            high = [-i for i in leaves + [x]]
            for i in leaves:
                edges.append((i, 2 * i + (1 if i > 0 else -1)))
            yield d, strip[:-1], other, edges, high


def finite(n):
    """Exact labels. Membership variables specify the second tree."""
    pool = IDPool()
    var = pool.id
    vertices = range(n + 1)
    lengths = range(2, n)  # 0N already fixed
    side = {d: [var() for _ in vertices] for d in lengths}
    edge = {d: [var() for _ in range(n + 1 - d)] for d in lengths}
    other = [var() for _ in vertices]
    incident = [[] for _ in vertices]
    with Solver(name="cadical195") as solver:
        add = solver.add_clause
        add([-other[0]])
        add([-other[n]])
        add([edge[n - 1][0]])
        for d in lengths:
            cut = side[d]
            add([-cut[0]])
            add([-cut[n]])
            add(edge[d])
            for e, f in combinations(edge[d], 2):
                add([-e, -f])
            for i, e in enumerate(edge[d]):
                j = i + d
                incident[i].append((d, e))
                incident[j].append((d, e))
                a, b = cut[i], cut[j]
                add([e, -a, b])
                add([e, a, -b])
                add([-e, -a, -b])
                add([-e, a, b])
                for k, word in [*side.items(), (0, other)]:
                    if k != d:
                        add([-e, -word[i], word[j]])
                        add([-e, word[i], -word[j]])

        for d, k in combinations(lengths, 2):
            # Rooted subtrees of the main tree are disjoint or nested.
            a, b, c = var(), var(), var()
            add([a, b, c])
            for i in vertices:
                x, y, t = side[d][i], side[k][i], other[i]
                add([-a, t, -x, -y])
                add([-b, t, x, -y])
                add([-c, t, -x, y])

        for d in range(2, n // 2 + 1):
            for order in (list(vertices), list(reversed(vertices))):
                far = var()
                ends = [side[d][v] for v in order[-d:]]
                add([-far, *ends])
                for u in ends:
                    add([far, -u])
                for i in range(1, d):
                    path = order[i::d]
                    first = side[d][path[0]]
                    leaf = edge[d][min(path[:2])]
                    choices = [leaf]
                    for q, bs, inside in SHAPES:
                        if q + 2 > len(path) or (q == 5 and len(path) > 8):
                            continue
                        flag = var()
                        choices.append(flag)
                        add([-flag, edge[d][min(path[q:q + 2])]])
                        for j in bs:
                            add([-flag, other[path[j]]])
                        for a, b in inside:
                            add([-flag, edge[d * (b - a)][min(path[a], path[b])]])
                    add([far, -first, *choices])
                    for k, e in incident[path[0]]:
                        if k != d:
                            add([far, -first, -leaf, -e])

        def label(i):
            return i if i >= 0 else n + i

        count = 0
        for d, strip, bs, es, high in starts():
            if abs(strip[-1]) + d > n:
                continue
            if len(strip) == 6 and abs(strip[-1]) + 3 * d <= n:
                continue
            positions = set(map(label, strip))
            second = set(map(label, bs))
            forced = [e if i in second else -e for i, e in enumerate(other)]
            forced += [e if i in positions else -e for i, e in enumerate(side[d])]
            forced += [edge[n - abs(x)][max(x, 0)] for x in high]
            for a, b in es:
                forced.append(edge[abs(a - b)][min(label(a), label(b))])
            count += 1
            if solver.solve(forced):
                model = set(solver.get_model())
                witness = [i for d in lengths for i, e in enumerate(edge[d])
                           if e in model]
                raise ValueError((n, witness))
    print(f"N = {n}, excluded {count} initial cases.", flush=True)


# For every N >= 61, the two length ranges are disjoint. The two
# strips of labels can overlap. A formal label used twice need not
# get the same value in this relaxation.
LOW, HIGH, WIDTH = 28, 32, 55
BOUND = LOW + HIGH + 1


def strips(start, solver):
    initial, segment, bs, links, high = start
    singleton, = bs
    var = IDPool().id
    add = solver.add_clause
    vertices = [s * i for i in range(1, WIDTH + 1) for s in (-1, 1)] + [0]
    low = list(range(2, LOW + 1))
    lengths = low + list(range(-1, -HIGH - 1, -1))
    side = {d: {i: var() for i in vertices} for d in lengths}
    edge = {}
    incident = {v: [] for v in vertices}

    def one(bits):
        add(bits)
        for a, b in combinations(bits, 2):
            add([-a, -b])

    def some(bits):
        v = var()
        for b in bits:
            add([v, -b])
        add([-v, *bits])
        return v

    def distinct(a, b):
        # True only for definitely different labels.
        if a * b >= 0:
            return a != b
        return abs(a) + abs(b) < BOUND

    for d in lengths:
        add([-side[d][0]])
        if d < 0:
            # Negative index -j denotes length N-j.
            pairs = [(i, i + d) for i in range(1 - d)]
        else:
            pairs = [(s * i, s * (i + d))
                     for i in range(WIDTH - d + 1) for s in (-1, 1)]
        for a, b in pairs:
            e = edge[d, a, b] = var()
            incident[a].append((d, e))
            incident[b].append((d, e))
            x, y = side[d][a], side[d][b]
            add([-e, -x, -y])
            add([-e, x, y])
            add([e, -x, y])
            add([e, x, -y])
            for k in lengths:
                if k != d:
                    u, v = side[k][a], side[k][b]
                    add([-e, u, -v])
                    add([-e, -u, v])
        if d < 0:
            one([edge[d, a, b] for a, b in pairs])
        else:
            # The cut edge may not appear in either strip.
            for (a, b), (u, v) in combinations(pairs, 2):
                if b * v > 0 or abs(a) + abs(v) < BOUND:
                    add([-edge[d, a, b], -edge[d, u, v]])

    for _, e in incident[singleton]:
        add([-e])
    for k, d in combinations(lengths, 2):
        a, b, c = var(), var(), var()
        add([a, b, c])
        for v in vertices:
            if distinct(v, singleton):
                x, y = side[k][v], side[d][v]
                add([-a, -x, -y])
                add([-b, x, -y])
                add([-c, -x, y])

    residues = {}
    for d in low:
        cut = side[d]
        r = [var() for _ in range(d)]
        one(r)
        for k, old in residues.items():
            g = gcd(k, d)
            for i, x in enumerate(r):
                for j, y in enumerate(old):
                    if (i - j) % g:
                        add([-x, -y])
        residues[d] = r

        # Exactly one residue path changes sides. Its left end has
        # depth i, its right end has depth (N-i) mod d.
        flip = [var() for _ in range(d)]
        one(flip)
        for i in range(d):
            for j in range(d):
                x, y, z = cut[i], cut[-j], r[(i + j) % d]
                add([-z, -flip[i], -x, -y])
                add([-z, -flip[i], x, y])
                add([-z, flip[i], -x, y])
                add([-z, flip[i], x, -y])
        for i in range(WIDTH - d + 1):
            add([-edge[d, i, i + d], flip[i % d]])
            for j in range(d):
                add([-edge[d, -i, -i - d], -r[j], flip[(j - i) % d]])

        # Propagate an arithmetic progression when only one list
        # of terminal labels has positive entries.
        for sign in (-1, 1):
            far = some([cut[-sign * i] for i in range(1, d)])
            for i in range(1, d):
                x, y, z = (sign * (i + k * d) for k in range(3))
                condition = [far, -cut[x]]
                add([*condition, cut[singleton], edge[d, x, y]])
                if x == singleton:
                    # Shape 1. The other shapes have 0 in the main tree.
                    if abs(z) <= WIDTH:
                        add([*condition, edge[d, y, z]])
                    for k, e in incident[y]:
                        if k != d:
                            add([*condition, -e])
                    for v in vertices:
                        if distinct(v, x) and distinct(v, y):
                            add([*condition, -cut[v]])
                else:
                    for k, e in incident[x]:
                        if k != d:
                            add([*condition, cut[singleton], -e])
                    # In all other shapes the singleton is at index
                    # 1 or 2, with at least one step left beyond it.
                    # Since |singleton| <= 14, d <= 14, and the
                    # index is < 3, it cannot be on the opposite strip.
                    if singleton not in (y, z):
                        add([*condition, -cut[singleton]])

    for v in vertices:
        if v in segment:
            add([side[initial][v]])
        elif all(distinct(v, w) for w in segment):
            add([-side[initial][v]])
    for a, b in links:
        add([edge[abs(a - b), a, b]])
    for v in high:
        add([edge[-abs(v), max(0, v), min(0, v)]])


def unbounded():
    for start in starts():
        d, strip, bs, _, _ = start
        if len(strip) == 6 or bs == {-8}:
            continue
        with Solver(name="cadical195") as solver:
            strips(start, solver)
            if solver.solve():
                raise ValueError((d, strip, bs))
        print(f"N >= {BOUND}, excluded {strip}, B = {bs}.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-n", type=int, default=13)
    parser.add_argument("--max-n", type=int, default=BOUND - 1)
    parser.add_argument("--skip-strips", action="store_true")
    args = parser.parse_args()
    small()
    for n in range(args.min_n, args.max_n + 1):
        finite(n)
    if not args.skip_strips:
        unbounded()


if __name__ == "__main__":
    main()
