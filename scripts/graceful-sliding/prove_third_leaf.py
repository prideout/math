# /// script
# requires-python = ">=3.10"
# dependencies = ["z3-solver"]
# ///
"""Bounds the number of leaves that cannot help to open a lock, for all N.

See workbook/graceful-sliding/unit-edge.md, "Opening a lock with two singleton
ends".

    uv run prove_third_leaf.py

The lock has the ends {x},{y} and misses d<e. All conditions on a label b that
is not usable are linear in N,x,y,d,e,b. z3 shows that five such labels cannot
exist if 2d<=N+1. Two controls must have solutions: four labels, and five
labels without the condition on d.
"""

from z3 import And, Ints, Not, Or, Solver, sat, unsat

N, x, y, d, e = Ints("N x y d e")


def inside(t):
    return And(0 <= t, t <= N)


def contact(z, length, u, v):
    """Whether z has a neighbor at this distance other than u and v."""
    ends = (z - length, z + length)
    return Or([And(inside(t), t != u, t != v) for t in ends])


def usable(b):
    def one(d, e):
        others = contact(x, e, b, y), contact(y, e, b, x)
        return And(contact(b, d, x, y), *others)

    return Or(one(d, e), one(e, d))


def solve(count, short):
    s = Solver()
    s.add(0 < x, x < y, y < N, 1 <= d, d < e, e < N, y - x != d, y - x != e)
    for z in (x, y):
        for length in (d, e):
            s.add(Or(inside(z - length), inside(z + length)))
    if short:
        s.add(2 * d <= N + 1)
    labels = Ints(" ".join(f"b{i}" for i in range(count)))
    for b in labels:
        s.add(inside(b), b != x, b != y, Not(usable(b)))
    for b, c in zip(labels, labels[1:]):
        s.add(b < c)
    return s.check()


assert solve(5, True) == unsat
assert solve(4, True) == sat
assert solve(5, False) == sat
print("at most four labels are not usable if 2d <= N+1")
