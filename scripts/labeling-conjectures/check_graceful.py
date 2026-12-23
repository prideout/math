#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["ortools"]
# ///
"""Check the computations in workbook/labeling-conjectures.md. Takes about a minute.

Needs gentreeg and geng from nauty ("brew install nauty") and compiles search.cpp. The searches
are exhaustive. Trees are lists of parents, with -1 for the root.
"""

import random
from collections import Counter, defaultdict, deque
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from itertools import combinations, pairwise
from math import isqrt
from pathlib import Path
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

from ortools.sat.python import cp_model

WORKERS = 9


# --- The greedy labeling and its completion (Theorems 1 and 2) ---

def neighbors(parent):
    adj = [[] for _ in parent]
    for v, p in enumerate(parent):
        if p >= 0:
            adj[v].append(p)
            adj[p].append(v)
    return adj


def sides(parent):
    side = []
    for p in parent:
        side.append(1 - side[p] if p >= 0 else 0)
    return side


def greedy(adj, u, v, rng):
    """Label the tree with 0 at u and the maximum at its neighbor v. Return the labels and M."""
    x, y, above, queue, tried, sums = {u: 0}, {}, {u: None}, deque([u]), -1, set()
    while queue:
        a = queue.popleft()
        children = [b for b in adj[a] if b != above[a]]
        rng.shuffle(children)
        if a == u:
            children.sort(key=lambda b: b != v)
        for b in children:
            tried += 1
            while x[a] + tried in sums:
                tried += 1
            above[b], y[b] = a, tried
            sums.add(x[a] + tried)
            for c in adj[b]:
                if c != a:
                    above[c], x[c] = b, len(x)
                    sums.add(x[c] + tried)
                    queue.append(c)
    M = len(x) + tried
    return x | {b: M - t for b, t in y.items()}, M, len(x)


def check_greedy(adj, u, v, rng):
    m = len(adj) - 1
    f, M, size = greedy(adj, u, v, rng)
    edges = [(f[a], f[b]) for a in range(m + 1) for b in adj[a] if a < b]
    lengths = {abs(a - b) for a, b in edges}
    assert len(set(f.values())) == m + 1 and len(lengths) == m
    assert f[u] == 0 and f[v] == M == max(f.values()) and M <= m + size - 1
    # Attach the unused labels, in increasing order, using the unused lengths in increasing order.
    labels = [l for l in range(M + 1) if l not in f.values()]
    unused = [d for d in range(1, M + 1) if d not in lengths]
    assert len(labels) == len(unused) and all(d <= l for l, d in zip(labels, unused))
    edges += [(l, l - d) for l, d in zip(labels, unused)]
    assert sorted(abs(a - b) for a, b in edges) == list(range(1, M + 1))
    component = list(range(M + 1))
    for a, b in edges:
        a, b = component[a], component[b]
        assert a != b
        component = [a if c == b else c for c in component]
    return M - m


def comet(k):
    return [-1] + [0] * k + list(range(1, k + 1))


def check_theorems(trees):
    rng, count = random.Random(1), 0
    for n in range(2, 12):
        for parent in trees(n):
            adj = neighbors(parent)
            for u in range(n):
                for v in adj[u]:
                    check_greedy(adj, u, v, rng)
                    count += 1
    for i in range(200):
        n = rng.randrange(20, 300)
        adj = neighbors([-1] + [rng.randrange(max(0, v - [n, 3][i % 2]), v) for v in range(1, n)])
        u = rng.randrange(n)
        check_greedy(adj, u, rng.choice(adj[u]), rng)
        count += 1
    for k in range(1, 100):  # floor(k * golden ratio) = floor((k + sqrt(5 k^2)) / 2)
        assert check_greedy(neighbors(comet(k)), 0, 1, rng) == (k + isqrt(5 * k * k)) // 2 - k
    print(f"Theorems 1 and 2: {count} labelings and completions, and 99 comets")


# --- The exact range for comets (Theorem 3) ---

def corner(w, hooked=False):
    """Pairs (x, y) with distinct small sums, where x and y run through 0, ..., w - 1. If the
    corner is hooked, then w is even, and x takes the value w instead of w - 1."""
    if hooked:
        return ([(2 * j, w - 1 - j) for j in range(w // 2 + 1)]
                + [(2 * j + 1, w // 2 - 2 - j) for j in range(w // 2 - 1)])
    return ([(2 * j, (w - 1) // 2 - j) for j in range((w + 1) // 2)]
            + [(2 * j + 1, w - 1 - j) for j in range(w // 2)])


def split(start, sizes):
    """Pair up four adjacent intervals from the outside in, and then the two elements that are left
    in the middle of the first two. Return the lower ends by difference."""
    lower = defaultdict(list)
    lower[(sizes[0] + sizes[1]) // 2].append(start + sizes[0] // 2)
    for size in sizes:
        for i in range(size // 2):
            lower[size - 1 - 2 * i].append(start + i)
        start += size
    return lower


def best_comet(k):
    """A bipartite labeling of the k-comet with the smallest range."""
    e = k // 3 + (k % 12 == 11)
    b, hooked = 2 * (e // 4), e % 4 == 3
    s, t, sizes = [(b, b, (b + 1, b - 1, b, b)), (b, b + 1, (b + 1, b + 1, b, b)),
                   (b + 1, b + 1, (b + 1, b + 1, b + 2, b)),
                   (b + 2, b + 1, (b + 3, b + 1, b + 2, b))][e % 4]
    w2 = 2 * t if hooked else min(2 * t + 1, k - e)
    w1 = k - e - w2
    c, q = s + w1, k + e - 1
    legs = corner(w1) + [(k - x, q - y) for x, y in corner(w2, hooked)]
    lower = split(w1, sizes) if e else {}
    for u in [*range(-s, 0), *range(1, t), t + hooked] if e else []:
        y = lower[abs(u)].pop()
        legs.append((c + u, y if u > 0 else y - u))
    assert len(legs) == k and not any(lower.values()) and k + q + 1 == 2 * k + e
    return [c] + [2 * k + e - y for _, y in legs] + [x for x, _ in legs], 2 * k + e


def can_split(differences):
    """Can consecutive integers be split into pairs with these differences? Exhaustive."""
    differences = sorted(differences, reverse=True)
    size = 2 * len(differences)

    def place(i, used):
        return i == len(differences) or any(
            place(i + 1, used | 1 << a | 1 << a + differences[i])
            for a in range(size - differences[i])
            if not (used >> a | used >> a + differences[i]) & 1)

    return place(0, 0)


def check_comets():
    for k in range(1, 301):
        check_bipartite(comet(k), *best_comet(k))
    for e in range(1, 9):
        found = any(can_split([*range(1, n + 1), *range(1, e - n + 1)]) for n in range(e + 1))
        assert found == (e % 4 != 3)
    print("Comets: range 2k + floor(k / 3) for k <= 300, and one more if k = 11 mod 12")


# --- Densities for arbitrary trees (Proposition 11) ---

def density_solution(beta, n, extra, exact):
    """The measures b * mu and l as lists of (interval, mass), the inner edges as (I, J, L, number),
    and the number of inner edges that count towards the part above one. If exact, q = w - 2."""
    b, w = 2 * beta, 2 + 2 * beta + extra
    q = w - 2 if exact else 7 * w / 6 - 2
    if b >= 4:
        return [((0, q), b)], [((0, q), extra)], [((0, 2), (0, q), (0, 2 + q), 2 + b - n)], 0
    g, e = beta / (2 + beta), (2 + b - n) / 2
    S, size, center = (2 * g, q - 2 * g), q - 4 * g, (1 - g, 1 + g)
    if n == 0:
        lower, first = [((0, 1 + g), e * (1 - g))], 2 * g * e
    else:
        t = max(0, 1 - 1 / beta)
        lower = [((0, 1 + g), t * (1 + g)), ((g, 1), (1 - t) * (1 - g))]
        first = t * (size - 7 * extra / 6 + 2 * g)
        if exact:
            first = 2 * g * beta * t / size * (size + 2 * g)
    edges = [(center, S, (1 + g, 1 + q - g), first)]
    for (u, v), number in lower:
        edges.append(((0, 1 - g), (0, 2 * g), (u, v), number))
        edges.append(((1 + g, 2), (q - 2 * g, q), (2 + q - v, 2 + q - u), number))
    rest = 2 * g * e - first
    if not exact:
        edges.append((center, S, (1 + 2 * g, 1 + q - 2 * g), rest))
    ends = [((0, 2 * g), 2 * g), ((q - 2 * g, q), 2 * g)]
    return ends + [(S, 2 * beta * g)], [(S, extra)], edges, rest if exact else 0


def density(parts):
    """Add up uniform measures (interval, mass). Return the steps as pairs (length, density)."""
    parts = [part for part in parts if part[1]]
    cuts = sorted({end for interval, _ in parts for end in interval})
    return [(t - s, sum(mass / (v - u) for (u, v), mass in parts if u <= s and t <= v))
            for s, t in pairwise(cuts)]


def check_density_solution(beta, n, extra, exact):
    b, w = 2 * beta, 2 + 2 * beta + extra
    mu, aside, edges, above = density_solution(beta, n, extra, exact)
    assert above >= 0 and all(number >= 0 for *_, number in edges)
    for I, J, L, number in edges:
        if number:
            lengths = [v - u for u, v in (I, J, L)]
            assert sum(I) + sum(J) == sum(L) and 2 * max(lengths) <= sum(lengths)
    inner = 2 + b - n
    x = [(I, number) for I, _, _, number in edges] + [(edges[0][0], above)]
    y = [(J, number) for _, J, _, number in edges] + [(edges[0][1], above)]
    assert all(d == inner / 2 for _, d in density(x)) and sum(k for k, _ in density(x)) == 2
    assert all(d == 0 for _, d in density(y + [(J, -mass * inner / b) for J, mass in mu]))
    assert all(d <= 1 for _, d in density(mu + aside))
    hub = [((1 + u, 1 + v), mass * n / b) for (u, v), mass in mu]
    hub += [((1 + u, 1 + v), mass) for (u, v), mass in aside]
    sums = density([(L, number) for _, _, L, number in edges] + hub)
    above += sum(k * (d - 1) for k, d in sums if d > 1)
    assert above <= (w / 6 if exact else 0)
    assert sum(k for k, _ in sums) <= (w if exact else 7 * w / 6)


def check_densities():
    count = 0
    for i in range(1, 401):
        beta = Fraction(i, 100)
        cases = [(Fraction(0), Fraction(0)), (min(Fraction(2), 2 * beta), Fraction(0))]
        if beta >= 1:
            cases += [(Fraction(2), Fraction(k, 30)) for k in (1, 3, 10, 30, 60, 100, 300, 3000)]
        for n, extra in cases:
            for exact in (False, True):
                check_density_solution(beta, n, extra, exact)
                count += 1
    print(f"Densities: {count} cases of Proposition 11")


# --- Constraint programs, for single trees ---

def solve(model, values=()):
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.max_time_in_seconds = 300
    status = solver.solve(model)
    assert status in (cp_model.OPTIMAL, cp_model.FEASIBLE, cp_model.INFEASIBLE)
    return None if status == cp_model.INFEASIBLE else [solver.value(v) for v in values]


def rooted_labels(parent, root, gracious=False):
    """A graceful (or even gracious) labeling with 0 at the root, or None."""
    model, m = cp_model.CpModel(), len(parent) - 1
    x = [model.new_int_var(0, m, "") for _ in parent]
    lengths = [model.new_int_var(1, m, "") for _ in range(m)]
    edges = [(v, p) for v, p in enumerate(parent) if p >= 0]
    for d, (v, p) in zip(lengths, edges):
        model.add_abs_equality(d, x[v] - x[p])
    model.add_all_different(x)
    model.add_all_different(lengths)
    model.add(x[root] == 0)
    if gracious:
        side = sides(parent)
        for v, p in edges:
            low, high = (v, p) if side[v] == side[root] else (p, v)
            model.add(x[low] < x[high])
    labels = solve(model, x)
    if labels:
        assert sorted(labels) == list(range(m + 1)) and labels[root] == 0
        assert len({abs(labels[v] - labels[p]) for v, p in edges}) == m
    return labels


def has_small_deficit(parent):
    """Is there a bipartite labeling with labels 0, ..., m and at least m - 1 lengths?"""
    model, m, side = cp_model.CpModel(), len(parent) - 1, sides(parent)
    low = side.count(0)
    x = [model.new_int_var(low, m, "") if s else model.new_int_var(0, low - 1, "") for s in side]
    model.add_all_different(x)
    having = [[] for _ in range(m + 1)]
    for v, p in enumerate(parent):
        if p < 0:
            continue
        is_length = [model.new_bool_var("") for _ in range(m + 1)]
        model.add_exactly_one(is_length[1:])
        high, small = (v, p) if side[v] else (p, v)
        model.add(x[high] - x[small] == sum(d * is_length[d] for d in range(1, m + 1)))
        for d in range(1, m + 1):
            having[d].append(is_length[d])
    missing = [model.new_bool_var("") for _ in range(m)]
    for d in range(1, m + 1):
        model.add(sum(having[d]) + missing[d - 1] >= 1)
    model.add(sum(missing) <= 1)
    return solve(model) is not None


# --- Van Bussel's exceptional trees of diameter four ---

def exceptional(a, b):
    """Is there no graceful labeling with 0 at a vertex whose two neighbors have a, b leaves?"""
    a, b, m = max(a, b), min(a, b), a + b + 2
    return not any(a == (b + 2 - x) * (r - 1) - x and not (x % 2 and r % 2)
                   for r in range(2, m // 2 + 1) for x in range(min(r - 1, b) + 1))


def is_exceptional_center(adj, v):
    return (len(adj[v]) == 2 and all(len(adj[u]) > 1 for u in adj[v])
            and all(len(adj[w]) == 1 for u in adj[v] for w in adj[u] if w != v)
            and exceptional(*[len(adj[u]) - 1 for u in adj[v]]))


# --- Implications between labelings (Propositions 6 and 7) ---

def check_bipartite(parent, f, N):
    """Check a bipartite range-relaxed labeling, and the one that it gives with distinct sums."""
    m, side = len(parent) - 1, sides(parent)
    edges = [(v, p) for v, p in enumerate(parent) if p >= 0]
    low = side[f.index(min(f))]
    top = max(l for l, s in zip(f, side) if s == low)
    assert len(set(f)) == m + 1 and 0 <= min(f) and max(f) <= N
    assert all(l > top for l, s in zip(f, side) if s != low)
    assert len({abs(f[v] - f[p]) for v, p in edges}) == m
    g = [l if s == low else top + 1 + N - l for l, s in zip(f, side)]
    sums = sorted(g[v] + g[p] for v, p in edges)
    assert len(set(g)) == m + 1 and 0 <= min(g) and max(g) <= N and len(set(sums)) == m
    if N == m:  # super edge-magic, and harmonious
        assert sums == list(range(sums[0], sums[0] + m))
        assert {l % m for l in g} == {s % m for s in sums} == set(range(m))


def check_gracious(parent, f, root, N, rng):
    """Check a gracious labeling, and the labelings that it gives if N = m."""
    m, side = len(parent) - 1, sides(parent)
    edges = [(p, v) if side[p] == side[root] else (v, p) for v, p in enumerate(parent) if p >= 0]
    assert f[root] == 0 and len(set(f)) == m + 1 and 0 <= min(f) and max(f) <= N
    assert all(f[u] < f[v] for u, v in edges) and len({f[v] - f[u] for u, v in edges}) == m
    if N > m:
        return
    lower = [s == side[root] for s in side]
    odd = [2 * l - (not s) for l, s in zip(f, lower)]
    assert len(set(odd)) == m + 1 and 0 <= min(odd) and max(odd) < 2 * m
    assert sorted(abs(odd[u] - odd[v]) for u, v in edges) == list(range(1, 2 * m, 2))
    big = [l + s for l, s in zip(f, lower)]
    assert all(len({b for b, s in zip(big, lower) if s == t}) == lower.count(t) for t in (0, 1))
    assert 1 <= min(big) and max(big) <= m
    assert sorted(big[v] - big[u] for u, v in edges) == list(range(m))
    # Replace each vertex v by an edge with ends (v, 0) and (v, 1), and attach the old edges at
    # random ends. The ends of old edges get the same color, and those of new edges do not.
    M, color = 2 * m + 1, [0] * (m + 1)
    big_edges = [((v, 0), (v, 1)) for v in range(m + 1)]
    for v, p in enumerate(parent):
        if p >= 0:
            i, j = rng.randrange(2), rng.randrange(2)
            color[v] = color[p] ^ i ^ j  # the color of (v, i) is color[v] ^ i
            big_edges.append(((v, i), (p, j)))
    h = {(v, i): M - 2 * f[v] if color[v] ^ i else 2 * f[v] for v in range(m + 1) for i in (0, 1)}
    assert sorted(h.values()) == list(range(M + 1))
    assert sorted(abs(h[a] - h[b]) for a, b in big_edges) == list(range(1, M + 1))


# --- Two copies of K_4 joined by an edge ---

def check_two_k4():
    """List the pairs of label sets of all vertex-relaxed graceful labelings."""
    lengths = {s: {b - a for a, b in combinations(s, 2)} for s in combinations(range(14), 4)}
    rulers = [s for s in lengths if len(lengths[s]) == 6]
    found = []
    for s, t in combinations(rulers, 2):
        if lengths[s] & lengths[t]:
            continue
        (bridge,) = set(range(1, 14)) - lengths[s] - lengths[t]
        if any(abs(a - b) == bridge for a in s for b in t):
            found.append((s, t))
    assert found and all(set(s) & set(t) for s, t in found)
    assert ((0, 1, 10, 13), (1, 6, 8, 12)) in found
    print(f"Two K_4: {len(found)} pairs of label sets, none of them disjoint")


def main():
    with TemporaryDirectory() as folder, ThreadPoolExecutor(WORKERS) as pool:
        search = Path(folder) / "search"
        source = Path(__file__).with_name("search.cpp")
        run(["clang++", "-std=c++20", "-O3", source, "-o", search], check=True)

        def generate(*args):
            return run(args, stdout=PIPE, text=True, check=True).stdout

        def trees(n):
            return [[int(p) - 1 for p in line.split()]
                    for line in generate("gentreeg", "-pq", str(n)).splitlines()]

        def shard(mode, n, i, k):
            command = ["geng", "-cq"] if mode == "relaxed" else ["gentreeg", "-pq"]
            graphs = generate(*command, str(n), f"{i}/{k}")
            return run([search, mode], input=graphs, stdout=PIPE, text=True, check=True).stdout

        def start(mode, n):
            k = WORKERS if n >= {"relaxed": 8, "gracious": 13}.get(mode, 15) else 1
            return [pool.submit(shard, mode, n, i, k) for i in range(k)]

        def fits(k, N):
            return run([search, "comet", str(k), str(N)], stdout=PIPE, check=True).stdout == b"1\n"

        too_small = {k: pool.submit(fits, k, best_comet(k)[1] - 1) for k in range(3, 12)}
        relaxed = {n: start("relaxed", n) for n in range(4, 9)}
        bipartite = {n: start("bipartite", n) for n in range(4, 17)}
        rooted = {n: start("rooted", n) for n in range(4, 17)}
        gracious = {n: start("gracious", n) for n in range(4, 15)}

        check_two_k4()
        check_theorems(trees)
        check_comets()
        check_densities()

        def lines(jobs):
            return [line for job in jobs for line in job.result().splitlines()]

        for n, jobs in relaxed.items():
            out = lines(jobs)
            counts = [line.split() for line in out if line.startswith("count ")]
            total, graceful = (sum(int(count[i]) for count in counts) for i in (1, 2))
            others = [line for line in out if line.startswith("counterexample")]
            print(f"Connected graphs, n = {n}: {total}, graceful {graceful}", *others)

        suspects = []
        for n, jobs in bipartite.items():
            out = [line.split("|") for line in lines(jobs)]
            counts = Counter()
            for excess, labels, tree in out:
                excess, parent = int(excess), [int(p) - 1 for p in tree.split()]
                check_bipartite(parent, [int(l) for l in labels.split()], n - 1 + excess)
                counts[excess] += 1
                if excess == 2:
                    suspects.append(parent)
            print(f"Bipartite excess, n = {n}:", dict(sorted(counts.items())))
        assert not any(pool.map(has_small_deficit, suspects))
        print(f"All {len(suspects)} trees with excess two have alpha-deficit at least two")

        rng, zero_free = random.Random(2), {}
        for n, jobs in gracious.items():
            found, zero_free[n] = 0, []
            for line in lines(jobs):
                result, labels, tree = line.split("|")
                kind, v = result.split()
                parent, v = [int(p) - 1 for p in tree.split()], int(v)
                f = [int(l) for l in labels.split()]
                check_gracious(parent, f, v, n - (kind == "found"), rng)
                if kind == "found":
                    found += 1
                else:
                    zero_free[n].append((parent, v))
            assert found == len(trees(n))
            assert not any(pool.map(lambda case: rooted_labels(*case, True), zero_free[n]))
            print(f"Gracious labelings, n = {n}: all {found} trees,",
                  f"{len(zero_free[n])} inner vertices without label 0")

        for n, jobs in rooted.items():
            out = lines(jobs)
            cases = []
            for line in out:
                if not line.startswith("roots"):
                    result, tree = line.split(" | ")
                    v, relaxed_ok = map(int, result.split())
                    parent = [int(p) - 1 for p in tree.split()]
                    cases.append((parent, v, relaxed_ok))
            failures = [case for case, labels in
                        zip(cases, pool.map(lambda case: rooted_labels(*case[:2]), cases))
                        if labels is None]
            assert all(ok for _, _, ok in failures)
            assert all(is_exceptional_center(neighbors(parent), v) for parent, v, _ in failures)
            expected = sum(exceptional(a, n - 3 - a) for a in range(1, n - 3) if 2 * a >= n - 3)
            assert len(failures) == expected
            assert all((parent, v) in zero_free.get(n, [(parent, v)]) for parent, v, _ in failures)
            print(f"Label 0 at inner vertices, n = {n}: {len(failures)} exceptions, all in D")

        assert not any(job.result() for job in too_small.values())
        print("Comets: no smaller range for 3 <= k <= 11")


if __name__ == "__main__":
    main()
