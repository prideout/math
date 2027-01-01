# /// script
# requires-python = ">=3.11"
# dependencies = ["z3-solver"]
# ///
"""Proves that systems with few labels outside F_m can grow, for all m.

See workbook/graceful-sliding/staircases.md, "Wide staircases".

    uv run prove_small_systems.py N GAP KIND DEPTH [PROCESSES]

A system has N labels u_1 < ... < u_N = m in U and N lengths in [1,m-1]. All
other labels of [1,m] are in Y, and the root has the labels [1-L,0] and
[m+1,m+R]. The number m is not fixed. There are finitely many trees on the root
and U, and whether a pair has a given length is linear in m, L, R, the labels
and the lengths.

With root labels, there is also a set X of labels in [1,m] that belong to the
root. It is an unknown predicate for the solver. Then m-c is not in X for each
length c.

GAP     an integer g for the condition L+R >= m-g, or "any" for no condition
KIND    "all" trees, or only those where m is a child of the "root". With "all+"
        and "root+" there are root labels. For "step" there are root labels, and
        slides may also lead to a tree with a reduction, possibly after one more
        slide that is not counted. This is an induction step, which needs the
        claim for fewer labels.
DEPTH   the largest number of slides

For each tree, z3 proposes numbers for which no known sequence of slides works.
The program finds the shortest sequence of slides to a tree that grows for these
numbers. Then it excludes all numbers for which the same sequence works, until
none are left. "slides" in the output lists how many trees need which number of
slides in the worst case. If some numbers need more than DEPTH slides, then the
tree is counted as "open", and the first such example is printed.
"""

import sys
import time
from collections import Counter
from functools import lru_cache
from itertools import combinations
from multiprocessing import Pool

from z3 import (
    And,
    Bool,
    BoolSort,
    Distinct,
    Function,
    Int,
    Ints,
    IntSort,
    Not,
    Or,
    Solver,
    is_true,
    sat,
    unsat,
)


class System:
    """The conditions on the numbers. Vertex 0 is the root, N has label m."""

    def __init__(self, n, gap, root_labels, step):
        m, left, right = Ints("m L R")
        label = [None, *(Int(f"u{i}") for i in range(1, n)), m]
        length = [Int(f"c{i}") for i in range(n)]
        self.n = n
        self.pairs = list(combinations(range(n + 1), 2))
        self.numbers = [m, left, right, *label[1:n], *length]
        self.conditions = [left >= 1, right >= 1, m > n, Distinct(*length)]
        self.conditions += [And(1 <= c, c < m) for c in length]
        self.conditions += [1 <= label[1]]
        self.conditions += [label[i] < label[i + 1] for i in range(1, n)]
        if gap is not None:
            self.conditions.append(left + right >= m - gap)

        in_x = Function("X", IntSort(), BoolSort()) if root_labels else None
        if root_labels:
            self.conditions += [Not(in_x(u)) for u in label[1:]]
            self.conditions += [Not(in_x(m - c)) for c in length]

        def outside(z):
            free = And(1 <= z, z <= m, *(z != u for u in label[1:]))
            return And(free, Not(in_x(z))) if root_labels else free

        def inner(z):
            return [And(1 <= z, z <= m, in_x(z))] if root_labels else []

        def joins(c, a, b):
            if a:
                return label[b] - label[a] == c
            low, high = label[b] - c, label[b] + c
            return Or(
                And(1 - left <= low, low <= 0),
                And(m < high, high <= m + right),
                *inner(low),
                *inner(high),
            )

        # joined[i, pair]: length i joins this pair. grows[i, v]: it joins v to Y
        self.joined, self.grows = {}, {}
        for i, c in enumerate(length):
            for a, b in self.pairs:
                name = Bool(f"joined_{i}_{a}_{b}")
                self.joined[i, (a, b)] = name
                self.conditions.append(name == joins(c, a, b))
            for v in range(1, n + 1):
                name = Bool(f"grows_{i}_{v}")
                self.grows[i, v] = name
                u = label[v]
                good = [outside(u - c), outside(u + c)]
                if step:
                    # Length c joins v to the root, and there is a reduction.
                    others = [d for j, d in enumerate(length) if j != i]
                    cases = [outside(m - c)]
                    if v < n:
                        cases.append(And([m - u != d for d in others]))
                    good.append(And(self.joined[i, (0, v)], Or(cases)))
                self.conditions.append(name == Or(good))


def reach(n, edges, skip):
    """The vertices joined to the root by the edges other than skip."""
    seen, changed = {0}, True
    while changed:
        changed = False
        for j, (a, b) in enumerate(edges):
            if j != skip and (a in seen) != (b in seen):
                seen |= {a, b}
                changed = True
    return seen


@lru_cache(None)
def slides(tree):
    """For each edge the vertices below it, and all slides of the tree."""
    n, moves, below = system.n, [], []
    for i in range(n):
        above = reach(n, tree, i)
        below.append([v for v in range(1, n + 1) if v not in above])
        for pair in system.pairs:
            if pair != tree[i] and (pair[0] in above) != (pair[1] in above):
                moves.append((i, pair, tree[:i] + (pair,) + tree[i + 1 :]))
    return below, moves


def shortest(tree, model, depth):
    """The names of the conditions for a shortest sequence, or None."""
    joined, grows = {}, {}

    def holds(table, names, key):
        if key not in table:
            table[key] = is_true(model.eval(names[key], model_completion=True))
        return table[key]

    queue, seen = [(tree, ())], {tree}
    for tree, used in queue:
        below, moves = slides(tree)
        for i, vs in enumerate(below):
            for v in vs:
                if holds(grows, system.grows, (i, v)):
                    return [*used, system.grows[i, v]]
        if len(used) < depth:
            for i, pair, other in moves:
                if other not in seen and holds(joined, system.joined, (i, pair)):
                    seen.add(other)
                    queue.append((other, (*used, system.joined[i, pair])))
    return None


def start(*setting):
    global system
    system = System(*setting)


def work(job):
    """The number of slides for the worst numbers, and an example if open."""
    tree, depth = job
    solver, most = Solver(), 0
    solver.add(system.conditions)
    solver.add([system.joined[i, pair] for i, pair in enumerate(tree)])
    while True:
        result = solver.check()
        if result == unsat:
            return most, None
        assert result == sat
        model = solver.model()
        names = shortest(tree, model, depth)
        if names is None:
            numbers = {str(x): model.eval(x) for x in system.numbers}
            return "open", f"{tree} {numbers}".replace("'", "")
        most = max(most, len(names) - 1)
        solver.add(Or([Not(name) for name in names]))


def main():
    n, gap = int(sys.argv[1]), None if sys.argv[2] == "any" else int(sys.argv[2])
    kind, depth = sys.argv[3], int(sys.argv[4])
    processes = int(sys.argv[5]) if len(sys.argv) > 5 else 4
    begin = time.time()
    setting = (n, gap, kind == "step" or kind.endswith("+"), kind == "step")
    start(*setting)
    # The lengths are not ordered, so we can take the pairs in increasing order.
    trees = [t for t in combinations(system.pairs, n) if len(reach(n, t, -1)) > n]
    if kind.startswith("root"):
        trees = [t for t in trees if (0, n) in t]
    count, example = Counter(), None
    with Pool(processes, start, setting) as pool:
        jobs = [(t, depth) for t in trees]
        for s, text in pool.imap_unordered(work, jobs, chunksize=4):
            count[s] += 1
            example = example or text
            if count.total() % 1000 == 0:
                print(count.total(), dict(count), file=sys.stderr, flush=True)
    table = " ".join(f"{s}:{count[s]}" for s in sorted(count, key=str))
    condition = "any L,R" if gap is None else f"L+R>=m-{gap}"
    print(f"|U|={n}, {condition}, {kind}: {len(trees)} trees, slides {table}", end="")
    print(f", {time.time() - begin:.0f} s")
    if example:
        print("  for example", example)


if __name__ == "__main__":
    main()
