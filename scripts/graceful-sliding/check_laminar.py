# /// script
# requires-python = ">=3.11"
# dependencies = ["python-sat==1.9.dev25"]
# ///

"""Check the rank-two and three-movable-length arguments.

See workbook/graceful-sliding/rank-two-links.md and movable-lengths.md.

With the longest edge present, run check_triangles.py --max-vertices 32
for the base cases. Here we check the extra base cases, the exact cuts
for 32 <= N < 65, and a necessary condition on two strips for N >= 65.
The last two checks also apply to trees with at most two movable lengths.
For 18 <= N < 32, check the trees separately.
"""

import argparse
from itertools import combinations
from math import gcd

from pysat.formula import IDPool
from pysat.solvers import Solver

from check_movers import moving
from check_triangles import check, forests

LOW = 28
HIGH = 36
WIDTH = 2 * LOW
BOUND = LOW + HIGH + 1

# A positive index denotes its own length. The index -j denotes N-j.
GAPS = (*range(2, 7), *range(0, -6, -1))


def extra_base():
    count = 0
    for n in range(2, 32):
        for edges, weight in forests(n, n):
            check(n, edges)
            count += weight
    print(f"Extra base cases, {count} forests including mirrors.", flush=True)


def laminar(add, var, cuts, vertices):
    for k, d in combinations(cuts, 2):
        # Disjoint positive sides, or an inclusion either way.
        a, b, c = var(), var(), var()
        add([a, b, c])
        for i in vertices:
            x, y = cuts[k][i], cuts[d][i]
            add([-a, -x, -y])
            add([-b, x, -y])
            add([-c, -x, y])


def check_moves(name, n):
    """Require a tree with at most one movable nonunit length."""
    with Solver(name=name) as solver:
        add = solver.add_clause
        var = IDPool().id
        vertices = range(n + 1)
        lengths = range(1, n + 1)
        cuts = {d: [var() for _ in vertices] for d in lengths}
        edge = {d: [var() for _ in range(n + 1 - d)] for d in lengths}
        extra = {d: var() for d in range(2, n)}
        add([edge[n - 1][0]])  # reflection
        for a, b in combinations(extra.values(), 2):
            add([-a, -b])
        for d, choices in edge.items():
            add([-cuts[d][0]])
            add(choices)
            for a, b in combinations(choices, 2):
                add([-a, -b])
            for i, e in enumerate(choices):
                j = i + d
                for k, bits in cuts.items():
                    x, y = bits[i], bits[j]
                    if d == k:
                        add([-e, -x, -y])
                        add([-e, x, y])
                        if d in extra:
                            # A second crossing pair would allow a slide.
                            add([extra[d], e, -x, y])
                            add([extra[d], e, x, -y])
                    else:
                        add([-e, -x, y])
                        add([-e, x, -y])
        laminar(add, var, cuts, vertices)
        if solver.solve():
            model = set(solver.get_model())
            p = tuple(next(i for i, e in enumerate(c) if e in model)
                      for c in edge.values())
            raise ValueError((n, p, moving(p)))
        print(f"N = {n}, excluded just two movable lengths.", flush=True)


def encode(solver, n=None, gap=None):
    """Use exact labels for finite n. Otherwise use two formal strips.

    In the latter case index i >= 0 means label i and index -1-j means
    N-j. In particular there can be two indices for the same label.
    Return the assumptions for each case and the edge variables.
    """
    add = solver.add_clause
    var = IDPool().id

    def right(i):
        return n - i if n else -1 - i

    def could_coincide(a, b):
        if n or (a < 0) == (b < 0):
            return a == b
        return abs(a - b) - 1 >= BOUND

    def one(bits):
        add(bits)
        for a, b in combinations(bits, 2):
            add([-a, -b])

    def some(bits):
        z = var()
        add([-z, *bits])
        for a in bits:
            add([z, -a])
        return z

    # For exact n all cases use one incremental solver. Omission
    # switches turn off one cut and all its choices of edge.
    vertices = range(n + 1) if n else range(-1 - WIDTH, WIDTH + 1)
    low = range(2, (n // 2 if n else LOW) + 1)
    high = range(0, -((n - 1) // 2 if n else HIGH) - 1, -1)
    lengths = [d for d in (*low, *high) if d != gap]
    omit = {d: var() for d in GAPS} if gap is None else {}
    if omit:
        one(list(omit.values()))

    def missing(d):
        return [omit[d]] if d in omit else []

    def pairs(d):
        if d <= 0:
            # The high edges always lie in the strips.
            return [(i, right(-d - i)) for i in range(1 - d)]
        if n:
            return [(i, i + d) for i in range(n + 1 - d)]
        return [(f(i), f(i + d)) for f in (int, right)
                for i in range(WIDTH + 1 - d)]

    edge = {d: {p: var() for p in pairs(d)} for d in lengths}
    bits = {d: {i: var() for i in vertices} for d in lengths}
    incident = {v: [] for v in vertices}
    for d in lengths:
        word = bits[d]
        add([-word[0]])
        positions = edge[d]
        for (i, j), e in positions.items():
            incident[i].append((d, e))
            incident[j].append((d, e))
            # e iff this pair crosses the cut. No other chosen edge
            # can cross it. Omitted cuts have all bits zero.
            a, b = word[i], word[j]
            add([-e, -a, -b])
            add([-e, a, b])
            add([e, -a, b])
            add([e, a, -b])
            if d in omit:
                add([-e, -omit[d]])
                add([-omit[d], -a])
                add([-omit[d], -b])
            for k in lengths:
                if k != d:
                    u, v = bits[k][i], bits[k][j]
                    add([-e, u, -v])
                    add([-e, -u, v])
        if n or d <= 0:
            one(missing(d) + list(positions.values()))
        else:
            # A low edge might be absent, or listed in both strips.
            for (i, j), (a, b) in combinations(positions, 2):
                if not could_coincide(i, b):
                    add([-positions[i, j], -positions[a, b]])

    if -1 in lengths:
        # Choose one reflection when the second-longest edge occurs.
        add(missing(-1) + [edge[-1][0, right(1)]])

    laminar(add, var, bits, vertices)

    residues = {}
    terminal = {}
    for d in low:
        if d not in lengths:
            continue
        cut = bits[d]
        if not n:
            # Guess N mod d with pairwise consistency.
            r = [var() for _ in range(d)]
            one(r)
            for k, old in residues.items():
                g = gcd(k, d)
                for i, x in enumerate(r):
                    for j, y in enumerate(old):
                        if (i - j) % g:
                            add([-x, -y])
            residues[d] = r

            # Exactly one path of step d changes sides, just once.
            flip = [var() for _ in range(d)]
            one(flip)
            for i in range(d):
                for j in range(d):
                    x, y, z = cut[i], cut[right(j)], r[(i + j) % d]
                    add([-z, -flip[i], -x, -y])
                    add([-z, -flip[i], x, y])
                    add([-z, flip[i], -x, y])
                    add([-z, flip[i], x, -y])
            for i in range(WIDTH + 1 - d):
                add([-edge[d][i, i + d], flip[i % d]])
                e = edge[d][right(i), right(i + d)]
                for j in range(d):
                    add([-e, -r[j], flip[(j - i) % d]])

        left_hit = some([cut[i] for i in range(d)])
        right_hit = some([cut[right(i)] for i in range(d)])
        for k, (a, b) in terminal.items():
            if d * k <= (n or BOUND) + 1 and gcd(d, k) == 1:
                add([-left_hit, -right_hit, -a, -b])
        terminal[d] = left_hit, right_hit

        # If one terminal strip is empty on this side of the cut,
        # the other terminal on this side must be a leaf.
        for far, label in ((right_hit, int), (left_hit, right)):
            for i in range(d):
                x, y = label(i), label(i + d)
                condition = [far, -cut[x]]
                pair = tuple(sorted((x, y))) if n else (x, y)
                add([*condition, edge[d][pair]])
                for k, e in incident[x]:
                    if k != d:
                        add([*condition, -e])
                for v in vertices:
                    if not could_coincide(v, x):
                        add([*condition, -cut[v]])
    cases = {d: [v] for d, v in omit.items()} if omit else {gap: []}
    return cases, edge


def exclude(name, n=None, gap=None):
    with Solver(name=name) as solver:
        cases, edge = encode(solver, n, gap)
        for d, assumptions in cases.items():
            if solver.solve(assumptions):
                model = set(solver.get_model())
                witness = {k: [p for p, e in pos.items() if e in model]
                           for k, pos in edge.items()}
                raise ValueError((n, d, witness))
        if n:
            print(f"N = {n}, excluded {len(cases)} gaps.", flush=True)
        else:
            length = str(gap) if gap > 0 else ("N" if not gap else f"N{gap}")
            print(f"N >= {BOUND}, excluded gap {length}.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", default="cadical195")
    parser.add_argument("--part",
                        choices=["base", "finite", "strips", "moves", "all"],
                        default="all")
    args = parser.parse_args()
    if args.part in ("all", "moves"):
        p = (7, 5, 2, 1, 8, 8, 4, 4, 0, 0, 6, 5, 4, 3, 0, 0, 0)
        if moving(p) != {1, 2}:
            raise ValueError("N = 17 example")
        f = (9, 2, 1, 9, 3, 5, 7, 8, 0, 0, 6, 0, 4, 0, 0, 0, 0)
        if moving((0,) + f) != {1, 2, 4} or moving((4,) + f) != {1, 2, 14}:
            raise ValueError("N = 18 example")
        for n in range(18, 32):
            check_moves(args.solver, n)
    if args.part in ("all", "base"):
        extra_base()
    if args.part in ("all", "finite"):
        for n in range(32, BOUND):
            exclude(args.solver, n=n)
    if args.part in ("all", "strips"):
        for d in GAPS:
            exclude(args.solver, gap=d)


if __name__ == "__main__":
    main()
