# /// script
# requires-python = ">=3.10"
# dependencies = ["networkx", "z3-solver"]
# ///
"""Proves the exchange claim with k=1 for all branches W of a given size.

See workbook/graceful-sliding/unit-edge.md, "Exchanging a leaf with a branch".

    uv run prove_exchange.py SIZE [clean] [part/parts]   prove one size
    uv run prove_exchange.py classes                     the last finite step of
                                                         the theorem on short
                                                         lengths, for any k
    uv run prove_exchange.py controls                    formulas that must fail

A pattern is a tree on the labels y0,y1,... of W together with the sign of the
difference along each edge. Up to reflection and symmetry there are finitely
many patterns of each size. For one pattern the labels, N, m and d are integer
variables. The recursion of the proof becomes a formula in linear inequalities
between them, so that z3 can show for all N at once that it always applies.

If z3 finds numbers where the recursion does not apply, a breadth-first search
finds the moves for these numbers. The same moves work whenever each of them
leads to the same label or to a label outside W and m. This is again a linear
condition. We exclude it and ask z3 again, until nothing is left. Each such
sequence of moves is replayed on the tree in which all labels outside W and m
are merged.

With "clean" only the splitting rule is used, which keeps the edges of W.

In "classes" the set P consists of m and the labels of W other than g. It is a
union of full residue classes modulo k. A pattern gives their sizes and the
place of m. If no rule applied, there would be as many lengths as "least" says
that lead from W only to g and m. z3 shows that there are not.
"""

import itertools
import multiprocessing
import sys
import time

import networkx as nx
import z3

OUT = -1  # the vertex for all labels outside W and m


class Pattern:
    """The variables and the recursion for one tree with signs."""

    def __init__(self, edges, signs, weak, unit=True):
        self.edges, self.n = edges, len(edges) + 1
        self.N, self.m, self.d = z3.Ints("N m d")
        self.k = z3.IntVal(1) if unit else z3.Int("k")
        self.y = [z3.Int(f"y{i}") for i in range(self.n)]
        y = self.y
        self.length = [
            y[b] - y[a] if s > 0 else y[a] - y[b] for (a, b), s in zip(edges, signs)
        ]
        self.solver = z3.SolverFor("QF_LIA")
        self.solver.add(1 <= self.m, self.m < self.N, self.d >= 1, self.k >= 1)
        self.solver.add(*[z3.And(1 <= v, v < self.N, v != self.m) for v in y])
        self.solver.add(z3.Distinct(*y), *[e >= 1 for e in self.length])
        lengths = self.length + [self.d, self.k]
        self.solver.add(z3.Distinct(*lengths))
        # m takes all lengths.
        self.solver.add(*[z3.Or(self.m >= e, self.m + e <= self.N) for e in lengths])
        self.known, self.contacts, self.rules = {}, {}, []
        everything = frozenset(range(self.n))
        self.solver.add(self.meets(everything, self.k, everything))
        self.solver.add(self.meets(everything, self.d, everything))
        self.goal = self.moves(everything, self.k, self.d, weak)
        self.solver.add(*self.rules)

    def inside(self, c):
        return z3.And(0 <= c, c <= self.N)

    def meets(self, B, e, S):
        """Some label of B has a neighbor at distance e outside S and m."""
        key = (B, e.sexpr(), S)
        if key not in self.contacts:
            self.contacts[key] = z3.Or(
                *[
                    z3.And(self.inside(c), c != self.m, *[c != self.y[j] for j in S])
                    for v in B
                    for c in (self.y[v] - e, self.y[v] + e)
                ]
            )
        return self.contacts[key]

    def m_in(self, e, S):
        return z3.Or(*[z3.Or(self.m - e == self.y[j], self.m + e == self.y[j]) for j in S])

    def m_out(self, e, S):
        return z3.Or(
            *[
                z3.And(self.inside(c), *[c != self.y[j] for j in S])
                for c in (self.m - e, self.m + e)
            ]
        )

    def sides(self, S, i):
        """The two parts of the tree on S without edge i."""
        part, stack = {self.edges[i][0]}, [self.edges[i][0]]
        while stack:
            v = stack.pop()
            for j, (a, b) in enumerate(self.edges):
                if j != i and v in (a, b) and a in S and b in S:
                    if (w := a + b - v) not in part:
                        part.add(w)
                        stack.append(w)
        return frozenset(part), S - part

    def moves(self, S, K, D, weak):
        """The rules move m from length K to D, where S hangs by length D."""
        key = (S, K.sexpr(), D.sexpr(), weak)
        if key in self.known:
            return self.known[key]
        base = z3.And(self.meets(S, K, S), self.meets(S, D, S))
        if len(S) == 1:
            self.known[key] = base
            return base
        # Three slides.
        options = [
            z3.And(self.m_in(K, S), self.m_out(D, S)),
            z3.And(self.m_in(D, S), self.m_out(K, S)),
        ]
        if weak:
            options.append(self.moves(S, K, D, False))
        inner = [i for i, (a, b) in enumerate(self.edges) if a in S and b in S]
        # Splitting.
        for i in inner:
            e, (P, Q) = self.length[i], self.sides(S, i)
            for A, B in ((P, Q), (Q, P)):
                hang = self.meets(A, D, S)
                options.append(
                    z3.And(
                        hang,
                        self.meets(B, K, S),
                        self.moves(B, K, e, False),
                        self.moves(A, e, D, weak),
                    )
                )
                options.append(
                    z3.And(
                        hang,
                        self.meets(B, e, S),
                        weak or self.meets(A, K, S),
                        self.moves(A, K, D, weak),
                    )
                )
        leaves = {}
        for v in S:
            at = [i for i in inner if v in self.edges[i]]
            if len(at) == 1:
                leaves[v] = at[0]
        if weak:
            # Leaf pairs.
            for u, v in itertools.combinations(sorted(leaves), 2):
                A, pair = S - {u, v}, frozenset((u, v))
                if A:
                    options.append(
                        z3.And(
                            self.meets(A, D, S),
                            self.m_out(K, pair),
                            self.meets(frozenset([u]), self.length[leaves[v]], S),
                            self.meets(frozenset([v]), self.length[leaves[u]], S),
                            self.moves(A, K, D, True),
                        )
                    )
            # Inner moves: the leaf w moves to B, then B and w leave together.
            for w, i in itertools.product(leaves, inner):
                if i == leaves[w]:
                    continue
                P, Q = self.sides(S - {w}, i)
                for A, B in ((P, Q), (Q, P)):
                    options.append(
                        z3.And(
                            z3.Or(
                                *[
                                    z3.Or(
                                        self.y[w] - K == self.y[c],
                                        self.y[w] + K == self.y[c],
                                    )
                                    for c in B
                                ]
                            ),
                            self.meets(frozenset([w]), self.length[i], S),
                            self.meets(A, D, S),
                            self.moves(A, self.length[leaves[w]], D, True),
                        )
                    )
        name = z3.Bool(f"r{len(self.known)}")
        self.known[key] = name
        self.rules.append(name == z3.And(base, z3.Or(*options)))
        return name


def is_tree(state, n):
    graph = nx.Graph(state)
    return (
        len(graph) == n + 2
        and graph.number_of_edges() == n + 1
        and nx.is_connected(graph)
    )


def search(N, m, d, y, edges):
    """Finds slides and leaf swaps that take m from length 1 to d.

    The vertices are those of W, then n for m, and OUT. A state lists the ends
    of the edges in W, of the edge of length d and of the unit edge.
    """
    n, label = len(y), list(y) + [m]
    where = {v: i for i, v in enumerate(label)}
    lengths = [abs(y[a] - y[b]) for a, b in edges] + [d, 1]
    q = len(lengths)

    def ends(v, i):
        e = lengths[i]
        return [
            (s, where.get(label[v] + s * e, OUT))
            for s in (-1, 1)
            if 0 <= label[v] + s * e <= N
        ]

    top = next((v, s) for v in range(n) for s, t in ends(v, q - 2) if t == OUT)
    first = min(ends(n, q - 1), key=lambda end: end[1] != OUT)
    start = [tuple(sorted(e)) for e in edges]
    start = tuple(start + [(OUT, top[0]), tuple(sorted((n, first[1])))])
    before, layer = {start: None}, [start]
    while layer:
        following = []
        for state in layer:
            if [i for i in range(q) if n in state[i]] == [q - 2]:
                path = []
                while before[state]:
                    state, move = before[state]
                    path.append(move)
                return top, first, path[::-1]
            touching = {v: [] for v in range(-1, n + 1)}
            for i, (a, b) in enumerate(state):
                touching[a].append((b, i))
                touching[b].append((a, i))

            def add(changes, move):
                new = list(state)
                for i, v, t in changes:
                    new[i] = tuple(sorted((v, t)))
                if (new := tuple(new)) not in before:
                    before[new] = state, move
                    following.append(new)

            for i in range(q):
                side, stack = {state[i][0]}, [state[i][0]]
                while stack:
                    for w, j in touching[stack.pop()]:
                        if j != i and w not in side:
                            side.add(w)
                            stack.append(w)
                if OUT in side:
                    side = set(touching) - side
                for v in side:
                    for s, t in ends(v, i):
                        if t not in side:
                            add([(i, v, t)], [(i, v, s, t)])
            leaves = [v for v in range(n + 1) if len(touching[v]) == 1]
            for u, v in itertools.combinations(leaves, 2):
                i, j = touching[u][0][1], touching[v][0][1]
                for (s, t), (s2, t2) in itertools.product(ends(u, j), ends(v, i)):
                    if t != v and t2 != u:
                        add([(j, u, t), (i, v, t2)], [(j, u, s, t), (i, v, s2, t2)])
        layer = following
    return None


def condition(pattern, found):
    """Replays the moves and returns when they work, as a linear condition."""
    top, first, path = found
    n, label = pattern.n, pattern.y + [pattern.m]
    lengths = pattern.length + [pattern.d, pattern.k]
    q, needs = len(lengths), []

    def place(state, i, v, s, t):
        c = label[v] + s * lengths[i]
        if t == OUT:
            others = [c != w for j, w in enumerate(label) if j != v]
            needs.append(z3.And(pattern.inside(c), *others))
        else:
            needs.append(c == label[t])
        state[i] = (v, t)

    state = [tuple(e) for e in pattern.edges] + [None, None]
    place(state, q - 2, *top, OUT)
    place(state, q - 1, n, *first)
    assert is_tree(state, n)
    for move in path:
        if len(move) == 2:  # a swap of two leaves
            (j, u, _, _), (i, v, _, _) = move
            for w, own in ((u, i), (v, j)):
                assert [h for h in range(q) if w in state[h]] == [own]
        for change in move:
            place(state, *change)
        assert is_tree(state, n)
    assert [h for h in range(q) if n in state[h]] == [q - 2]  # m is on length d
    return z3.And(*needs)


def patterns(n):
    """All trees with signs up to symmetry and reflection."""
    for tree in nx.nonisomorphic_trees(n):
        edges = list(nx.bfs_edges(tree, 0))
        match = nx.algorithms.isomorphism.GraphMatcher(tree, tree)
        symmetries, seen = list(match.isomorphisms_iter()), set()
        for signs in itertools.product((1, -1), repeat=n - 1):
            if signs in seen:
                continue
            yield edges, signs
            sign = {}
            for (a, b), s in zip(edges, signs):
                sign[a, b], sign[b, a] = s, -s
            for f in symmetries:
                image = tuple(sign[f[a], f[b]] for a, b in edges)
                seen |= {image, tuple(-s for s in image)}


def prove(job):
    edges, signs, clean = job
    begin, pattern = time.time(), Pattern(edges, signs, not clean)
    pattern.solver.add(z3.Not(pattern.goal))
    extra = 0
    while (answer := pattern.solver.check()) == z3.sat:
        model = pattern.solver.model()
        value = lambda v: model.eval(v, model_completion=True).as_long()
        numbers = [value(v) for v in (pattern.N, pattern.m, pattern.d)]
        y = [value(v) for v in pattern.y]
        found = None if clean else search(*numbers, y, edges)
        if found is None:
            return f"open, for example (N,m,d)={numbers}, y={y}", edges, signs, extra, 0
        works = condition(pattern, found)
        assert z3.is_true(model.eval(works, model_completion=True))
        pattern.solver.add(z3.Not(works))
        extra += 1
    result = "proved" if answer == z3.unsat else "unknown"
    return result, edges, signs, extra, time.time() - begin


def class_patterns(most):
    """Classes have n or n+1 labels. The first one has m at place pos."""
    for c in range(1, most // 2 + 1):
        for n in range(2, most // c + 1):
            for larger in range(c):
                if c * n + larger > most:
                    continue
                for first in [n, n + 1] if larger else [n]:
                    rest = larger - (first > n)
                    sizes = [first] + [n + 1] * rest + [n] * (c - 1 - rest)
                    for pos in range(first):
                        yield sizes, pos


def least(sizes, pos):
    """A lower bound for the number of edges whose branch is not closed."""
    parts = [size for size in (pos, sizes[0] - 1 - pos) if size]
    single = parts.count(1)
    others = len(parts) - single + len(sizes) - 1
    clusters = single + (others // 2 if len(sizes) > 1 else 0)
    return sum(sizes) - 1 - clusters


def refute(job, fewer=0):
    sizes, pos = job
    solver = z3.SolverFor("QF_LIA")
    N, k, g, d = z3.Ints("N k g d")
    lowest = [z3.Int(f"b{i}") for i in range(len(sizes))]
    P = [b + j * k for b, size in zip(lowest, sizes) for j in range(size)]
    m, V = P[pos], P[:pos] + P[pos + 1 :]
    inside = lambda c: z3.And(0 <= c, c <= N)
    takes = lambda y, e: z3.Or(y >= e, y + e <= N)
    only = lambda y, e, X: z3.And(  # all neighbors of y at distance e are in X
        *[z3.Or(z3.Not(inside(c)), *[c == x for x in X]) for c in (y - e, y + e)]
    )
    solver.add(k >= 1, 1 <= g, g < N, z3.Distinct(*lowest, z3.IntVal(0)))
    for b, size in zip(lowest, sizes):
        solver.add(1 <= b, b < k, b + (size - 1) * k < N, b + size * k > N)
    for i in range(1, len(sizes) - 1):
        if sizes[i] == sizes[i + 1]:
            solver.add(lowest[i] < lowest[i + 1])
    solver.add(takes(g, k), *[z3.And(g != p, g + k != p, g - k != p) for p in P])
    # Length d leads from W and m only to W and m, except at g.
    solver.add(d >= 1, d != k, takes(m, d), only(m, d, V + [g]))
    solver.add(z3.Not(only(g, d, P)), *[only(v, d, P + [g]) for v in V])
    before = 0
    for i in range(least(sizes, pos) - fewer):
        e = z3.Int(f"e{i}")
        solver.add(e > before, e != k, e != d, *[takes(y, e) for y in P + [g]])
        solver.add(*[only(v, e, P + [g]) for v in V])
        before = e
    return solver.check() == z3.unsat, sizes, pos


def classes(most=11):
    jobs = list(class_patterns(most))
    with multiprocessing.Pool(max(1, multiprocessing.cpu_count() - 3)) as pool:
        results = pool.map(refute, jobs, chunksize=1)
    for ok, sizes, pos in results:
        if not ok:
            print(f"  open: sizes {sizes}, place of m {pos}")
    print(f"classes with at most {most} labels: refuted "
          f"{sum(ok for ok, _, _ in results)} of {len(jobs)} patterns")


def controls():
    """The formulas are not contradictory: these must have solutions."""
    for n, weak, unit in ((5, False, True), (3, False, False), (5, True, False)):
        count = total = 0
        for edges, signs in patterns(n):
            pattern = Pattern(edges, signs, weak, unit)
            if pattern.solver.check() != z3.sat:
                sys.exit("the hypotheses are contradictory")
            pattern.solver.add(z3.Not(pattern.goal))
            if not unit:  # k is less than all lengths in W
                pattern.solver.add(*[pattern.k < e for e in pattern.length])
            total += 1
            count += pattern.solver.check() == z3.sat
        rules = "all rules" if weak else "splitting"
        print(f"{n} labels, {rules}, k{'=1' if unit else ' any'}: "
              f"{count} of {total} patterns left open")
        assert count
    jobs = list(class_patterns(7))
    count = sum(not refute(job, fewer=1)[0] for job in jobs)
    print(f"classes, one length fewer: {count} of {len(jobs)} patterns left open")
    assert count


def main():
    if sys.argv[1:] == ["controls"]:
        return controls()
    if sys.argv[1:] == ["classes"]:
        return classes()
    n, clean = int(sys.argv[1]), "clean" in sys.argv[2:]
    part, parts = 0, 1
    for word in sys.argv[2:]:
        if "/" in word:
            part, parts = map(int, word.split("/"))
    begin = time.time()
    jobs = [(*p, clean) for p in patterns(n)][part::parts]
    proved = needed = most = slowest = 0
    with multiprocessing.Pool(max(1, multiprocessing.cpu_count() - 3)) as pool:
        for result, edges, signs, extra, seconds in pool.imap_unordered(prove, jobs):
            if result == "proved":
                proved += 1
            else:
                print(f"  {result}: edges {edges}, signs {signs}", flush=True)
            needed, most = needed + (extra > 0), max(most, extra)
            slowest = max(slowest, seconds)
    print(f"{n} labels{', splitting only' if clean else ''}: proved {proved} of "
          f"{len(jobs)} patterns; {needed} needed searches, at most {most} each; "
          f"{time.time() - begin:.0f} s, slowest {slowest:.0f} s")


if __name__ == "__main__":
    main()
