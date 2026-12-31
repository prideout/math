# /// script
# requires-python = ">=3.11"
# dependencies = ["python-sat==1.9.dev25"]
# ///

"""Look for a disconnected rank-one link.

See workbook/graceful-sliding/homology.md.

Each candidate is a forest on [0,N] with components A,B. We enumerate
the possible B up to reflection, then solve for the edges on A, their
fundamental cuts, and a nonconstant coloring of the cross distances.
"""

import argparse
from itertools import combinations

from pysat.formula import IDPool
from pysat.solvers import Solver


def candidates(n):
    # Here n is the largest label, not the number of vertices.
    for x in range(1, n // 2 + 1):
        yield (x,)
    for gap in range(2, n):
        for x in range(1, (n - gap) // 2 + 1):
            if x < gap and x + 2 * gap > n:
                yield (x, x + gap)


def counterexample(n, other, solver):
    main = set(range(n + 1)).difference(other)
    distances = {abs(x - y) for x in main for y in other}
    lengths = set(range(2, n + 1))
    if len(other) == 2:
        lengths.remove(other[1] - other[0])

    variable = IDPool().id
    add = solver.add_clause
    blue = {d: variable(("color", d)) for d in distances}
    add([-blue[1]])
    add(list(blue.values()))

    cuts = {}
    edges = {}
    for d in sorted(lengths):
        side = cuts[d] = [variable(("cut", d, x)) for x in range(n + 1)]
        for y in other:
            add([-side[y]])
        if d not in distances:
            add([-side[0]])  # Choose either orientation.

        # Exactly one length-d pair crosses this cut, the chosen
        # edge of the tree on A. No length-d contact with B can
        # touch the detached side.
        choices = edges[d] = {}
        for i in range(n + 1 - d):
            x, y = side[i], side[i + d]
            if i not in main or i + d not in main:
                add([-x])
                add([-y])
                continue
            z = choices[i] = variable(("edge", d, i))
            # z iff x XOR y
            add([x, y, -z])
            add([-x, -y, -z])
            add([x, -y, z])
            add([-x, y, z])
        add(list(choices.values()))
        for x, y in combinations(choices.values(), 2):
            add([-x, -y])

        # Every contact at a detached vertex has the color of d.
        if d in distances:
            for i in main:
                for j in other:
                    x, y = blue[abs(i - j)], blue[d]
                    add([-side[i], x, -y])
                    add([-side[i], -x, y])

    # A chosen edge must not cross any of the OTHER cuts. Thus the
    # cut-edge pairing is the identity matrix. The chosen edges are
    # independent, and there are exactly |A|-1 of them.
    for k, choices in edges.items():
        for i, z in choices.items():
            for d, side in cuts.items():
                if k != d:
                    x, y = side[i], side[i + k]
                    add([-z, x, -y])
                    add([-z, -x, y])

    if not solver.solve():
        return None
    model = set(solver.get_model())
    result = {
        d: i
        for d, choices in edges.items()
        for i, z in choices.items()
        if z in model
    }
    if len(other) == 2:
        result[other[1] - other[0]] = other[0]
    positions = tuple(result[d] for d in range(2, n + 1))
    return positions, sorted(d for d, z in blue.items() if z in model)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-vertices", type=int, default=4)
    parser.add_argument("--max-vertices", type=int, default=20)
    parser.add_argument("--solver", default="cadical195")
    args = parser.parse_args()
    if not 4 <= args.min_vertices <= args.max_vertices:
        parser.error("need 4 <= min-vertices <= max-vertices")
    print("vertices  sets B  status")
    for order in range(args.min_vertices, args.max_vertices + 1):
        for count, other in enumerate(candidates(order - 1), 1):
            with Solver(name=args.solver) as solver:
                witness = counterexample(order - 1, other, solver)
            if witness:
                raise SystemExit(f"Candidate at {order}: {other}, {witness}")
        print(order, count, "UNSAT", sep="\t", flush=True)


if __name__ == "__main__":
    main()
