# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Test the lock polynomials by sparse elimination over F_2.

The rows indexed by monomials use formal flow variables, or optionally
variables on the Boolean cube. Compare to two direct connectivity tests
and add the linear conditions for parallel exchanges.
"""

import argparse
from collections import Counter, defaultdict
from heapq import heappop, heappush
from itertools import combinations


class Classes:
    def __init__(self):
        self.p = {}

    def find(self, x):
        a = self.p
        v = a.setdefault(x, x)
        while v != a[v]:
            v = a[v]
        while x != v:
            a[x], x = v, a[x]
        return v

    def link(self, u, v):
        self.p[self.find(u)] = self.find(v)

    def count(self):
        return len({self.find(x) for x in self.p})


def steps(mask):
    while mask:
        yield mask & -mask
        mask &= mask - 1


def cycle_variables(n, colors):
    """One independent variable per chord of a breadth first tree."""
    adj = [[] for _ in range(n)]
    for edges in colors:
        for e in edges:
            x, y = e[:2]
            adj[x].append((y, e))
            adj[y].append((x, e))
    paths = {0: set()}
    queue = [0]
    for x in queue:
        for y, e in adj[x]:
            if y not in paths:
                paths[y] = paths[x] | {e}
                queue.append(y)
    assert len(paths) == n
    fixed = set().union(*paths.values())
    forms = defaultdict(int)
    var = 1
    # Each variable gets enough bits to encode its exponent.
    width = (n - 1).bit_length()
    for edges in colors:
        for e in edges:
            if e not in fixed:
                x, y = e[:2]
                for f in (paths[x] ^ paths[y]) | {e}:
                    forms[f] |= var
                var <<= width
    for row in adj:
        value = 0
        for _, e in row:
            value ^= forms[e]
        assert not value
    return forms


def multiply(factors, boolean):
    terms = {0}
    for factor in sorted(factors, key=int.bit_count):
        out = set()
        for bit in steps(factor):
            if boolean:
                for term in terms:
                    # Squaring may identify two different terms.
                    key = term | bit
                    if key in out:
                        out.remove(key)
                    else:
                        out.add(key)
            else:
                out.symmetric_difference_update(t + bit for t in terms)
        terms = out
    return terms


def formal_kernel(columns):
    """Eliminate from the largest monomial down. Keep only the original
    factors and a set of column indices per outstanding combination.
    """
    heap = []
    queue = defaultdict(list)
    factors = [Counter(col) for col in columns]

    def leading(col):
        return sum(cnt << (form.bit_length() - 1)
                   for form, cnt in col.items())

    def enqueue(power, ids):
        if not queue[power]:
            heappush(heap, -power)
        queue[power].append(ids)

    for index, col in enumerate(factors):
        if 0 in col:
            yield {index}
        else:
            enqueue(leading(col), {index})
    while heap:
        power = -heappop(heap)
        group = queue.pop(power)
        if len(group) == 1:
            continue
        pivot = min(group, key=len)
        for rest in group:
            if rest is pivot:
                continue
            ids = pivot ^ rest
            common = factors[next(iter(ids))]
            for i in ids:
                common = common & factors[i]
                if not common:
                    break
            # Factoring first is particularly useful for high degrees.
            terms = set()
            for i in ids:
                terms ^= multiply((factors[i] - common).elements(), False)
            if not terms:
                yield ids
            else:
                lower = leading(common) + max(terms)
                assert lower < power
                enqueue(lower, ids)


def kernel(columns):
    """Return a basis for dependencies on the columns, as index sets."""
    pivots = {}
    for i, col in enumerate(columns):
        used = {i}
        while col:
            j = max(col)
            if j not in pivots:
                pivots[j] = col, used
                break
            vec, labels = pivots[j]
            col ^= vec
            used ^= labels
        else:
            yield used


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            j = row.bit_length()
            if j not in pivots:
                pivots[j] = row
                break
            row ^= pivots[j]
    return len(pivots)


def interval(n):
    """n vertices after contraction of the longest edge."""
    return [
        [(x, (x + d) % n, d, x) for x in range(n + 1 - d)]
        for d in range(1, n)
    ]


def example():
    # The first class spans. Every other pair of colors spans as well.
    return [[(0, 1), (1, 2), (2, 3), (3, 4)], [(0, 2), (1, 4)],
            [(0, 3), (2, 4)], [(0, 4), (1, 3)]]


def cuts(n, colors):
    """Generate the forests omitting one more color than the first."""
    def rec(i, word, forest, omitted):
        if i == -1:
            if omitted is not None:
                yield word, forest, omitted
            return
        if omitted is None:
            yield from rec(i - 1, word, forest, i)
        for e in colors[i]:
            x, y = word[e[0]], word[e[1]]
            if x != y:
                nxt = word.replace(bytes([y]), bytes([x]))
                yield from rec(i - 1, nxt, (e,) + forest, omitted)

    yield from rec(len(colors) - 1, bytes(range(n)), (), None)


def joins(word, edges):
    out = defaultdict(list)
    for e in edges:
        x, y = word[e[0]], word[e[1]]
        if x != y:
            out[min(x, y), max(x, y)].append(e)
    return out


def partition(n, forest):
    word = bytes(range(n))
    for e in forest:
        u, v = word[e[0]], word[e[1]]
        assert u != v
        word = word.replace(bytes([u]), bytes([v]))
    return word


def detour(n, colors, f, g, i):
    """Find an exchange path from f to g using only independent unions."""
    adj = [[] for _ in range(n)]
    for j, e in enumerate(f):
        x, y = e[:2]
        adj[x].append((y, j))
        adj[y].append((x, j))
    root = {}
    path = {}
    for x in range(n):
        if x in root:
            continue
        root[x], path[x] = x, set()
        queue = [x]
        for u in queue:
            for v, j in adj[u]:
                if v not in root:
                    root[v], path[v] = x, path[u] | {j}
                    queue.append(v)
    x, y = g[i][:2]
    assert root[x] == root[y]
    active = sorted(path[x] ^ path[y])
    assert i in active
    prev = dict.fromkeys(active)
    for j in active:
        for e in colors[j]:
            x, y = e[:2]
            if root[x] != root[y]:
                a, b = [f], [g]
                while True:
                    for row in (a, b):
                        row.append(row[-1][:j] + (e,) + row[-1][j + 1:])
                    if prev[j] is None:
                        break
                    j, e = prev[j]
                if j == i:
                    assert a[-1] == b[-1]
                    b.pop()
                result = a + b[::-1]
                assert len(result) - 1 <= 2 * (n - 2).bit_length() + 1
                for left, right in zip(result, result[1:]):
                    diff = [v for u, v in zip(left, right) if u != v]
                    assert len(diff) == 1
                    partition(n, left + tuple(diff))
                return result
            for k in sorted(path[x] ^ path[y]):
                if k not in prev:
                    active.append(k)
                    prev[k] = (j, e)
    raise AssertionError("no exit")


def data(n, system):
    """Compare projected forests directly and record the lock data."""
    unit, *colors = system
    projected = Classes()
    lifted = Classes()
    all_options = Classes()
    equations = []
    locks = []
    paths = Counter()
    for word, forest, i in cuts(n, colors):
        a, b = joins(word, unit), joins(word, colors[i])
        locked = len(a) == 2 and a.keys() == b.keys()
        k = len(locks)
        if locked:
            locks.append((forest, *b.values()))
        line = []
        for join, edges in b.items():
            for e in edges:
                line.append((join, forest[:i] + (e,) + forest[i:]))
        for _, f in line:
            for dsu in (projected, lifted, all_options):
                dsu.find(f)
        if len(b) == 1:
            for _, g in line[1:]:
                route = detour(n, colors, line[0][1], g, i)
                paths[len(route) - 1] += 1
        for (x, f), (y, g) in combinations(line, 2):
            if x == y:
                if len(b) > 1:
                    lifted.link(f, g)
                all_options.link(f, g)
                continue
            # For vertices on different joins an independent exchange
            # lifts if the unit graph offers a third join.
            if a.keys() - {x, y}:
                lifted.link(f, g)
                all_options.link(f, g)
            if projected.find(f) != projected.find(g):
                projected.link(f, g)
                equations.append((f, g, k if locked else -1))
    assert projected.count() == 1
    return locks, lifted.count(), all_options, equations, paths


def trace_kernel(basis, all_options, equations):
    # Solve along a spanning tree of the projected graph. Equalities
    # along all actual liftable exchanges must still hold.
    value = defaultdict(int)
    for i, indices in enumerate(basis):
        for j in indices:
            value[j] |= 1 << i
    adj = defaultdict(list)
    for f, g, k in equations:
        adj[f].append((g, value[k]))
        adj[g].append((f, value[k]))
    if not adj:
        return 0
    q = [next(iter(adj))]
    mark = {q[0]: 0}
    for x in q:
        for y, delta in adj[x]:
            if y not in mark:
                mark[y] = mark[x] ^ delta
                q.append(y)
    assert len(mark) == len(all_options.p)
    return rank(mark[x] ^ mark[all_options.find(x)] for x in q)


def solve(n, system, boolean):
    forms = cycle_variables(n, system[1:])
    locks, before, after, path, paths = data(n, system)

    def columns():
        for forest, u, v in locks:
            factors = [forms[e] for e in forest]
            for group in (u, v):
                factor = 0
                for e in group:
                    factor ^= forms[e]
                factors.append(factor)
            yield multiply(factors, True) if boolean else factors

    basis = list(kernel(columns()) if boolean else formal_kernel(columns()))
    extra = None
    if not boolean:
        assert len(basis) == before - 1
        extra = trace_kernel(basis, after, path)
        assert len(basis) - extra == after.count() - 1
    counts = dict(sorted(paths.items()))
    return len(locks), len(basis), extra, after.count(), counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=9)
    parser.add_argument("--binary", action="store_true")
    args = parser.parse_args()
    print("N locks nullity extra-rank components lengths")
    print("K5", *solve(5, example(), args.binary))
    for n in range(3, args.max_n + 1):
        print(n, *solve(n, interval(n), args.binary), flush=True)
