#!/usr/bin/env -S uv run --no-project
"""Check graceful-nullstellensatz.md and graceful-six-parents.md."""

from itertools import combinations, combinations_with_replacement
from itertools import permutations, product
from math import comb, factorial, lcm, prod


def delta(values):
    return prod(y - x for x, y in combinations(values, 2))


def moments(signs, parents, lists):
    """Calculate all first moments on one grid, clearing denominators."""
    n = len(signs)
    b = signs.count(-1)
    c = (-1)**(n*(n-1)//2 + (b-1)//2)
    c *= factorial(b-1) * factorial(n-b-1) * comb((n-2)//2, (b-1)//2)

    weights = [{x: prod(x - y for y in row if y != x) for x in row}
               for row in lists]
    scale = prod(lcm(*row.values()) for row in weights)
    values = [0] * n
    for xs in product(*lists):
        if len(set(xs)) < n:
            continue
        lengths = [s*(x-p) for s, x, p in zip(signs, xs, parents)]
        if len(set(lengths)) < n:
            continue
        denominator = prod(row[x] for row, x in zip(weights, xs))
        f = delta(xs) * delta(lengths) * (scale // denominator)
        for i, x in enumerate(xs):
            values[i] += f*x
    for s, p, value in zip(signs, parents, values):
        rhs = sum(sum(row) - n//2*(p+q)
                  for sign, q, row in zip(signs, parents, lists) if sign == -s)
        assert value == scale*c*s*rhs


def column_test(n, d):
    """Check the kernel of the last column after truncating all exponents."""
    m = d*(n-1)
    orders = list(permutations(range(n)))
    for e in range(m):
        powers = [*range(0, m, d), e]
        # Equivariance lets us use the descending first permutation
        # and all reorderings of the resulting coefficient rows.
        coefficients = {}
        for order in orders:
            exps = tuple(n-1-i + powers[j] for i, j in enumerate(order))
            if max(exps) >= m:
                continue
            # Expand over all orders of both determinants. The two
            # signs change together in a simultaneous row permutation.
            sign = 1 if delta(order) > 0 else -1
            special = order.index(n-1)
            for rows in orders:
                key = tuple(exps[j] for j in rows)
                vector = coefficients.setdefault(key, [0]*n)
                vector[rows.index(special)] += sign

        pivots = {}
        for row in coefficients.values():
            if e % d == 0:
                assert sum(row) == 0
            for j in range(n):
                if row[j] == 0:
                    continue
                if j not in pivots:
                    pivots[j] = row
                    break
                pivot = pivots[j]
                row = [pivot[j]*x - row[j]*y for x, y in zip(row, pivot)]
        assert len(pivots) == n-1 + (e % d != 0)


def mixed_assignments(n, cut=None):
    """Exhaust assignments for the six parents, optionally keeping a gap."""
    # Counts run through offsets -1,0,1 on the left, then on the right.
    states = {(0, (0,)*6)}
    for i in range(n):
        next_states = set()
        for request, (right, d) in enumerate(product((0, 1), (-1, 0, 1))):
            j = (n-1-i if right else i) + d
            if not 0 <= j < n:
                continue
            if cut is not None:
                if i in (cut-1, cut) and request != 1:
                    continue
                if ((i < cut) != (j < cut)) != right:
                    continue
            for used, counts in states:
                if used & (1 << j):
                    continue
                changed = list(counts)
                changed[request] += 1
                next_states.add((used | (1 << j), tuple(changed)))
        states = next_states
    return {counts for _, counts in states}


def mixed_criterion(counts):
    n = sum(counts)
    if not counts[1] and counts[4]:
        counts = counts[3:] + counts[:3]
    lneg, left, lpos, rneg, right, rpos = counts
    a = lneg+lpos
    b = rneg+rpos
    if not left:
        return lneg == lpos and rneg == rpos
    if not b and not right:
        return lneg == lpos
    if (a+b-(n-1)*(b+right)) % 2:
        return False
    if right:
        return True
    if n % 2 and a == 0 and rneg % 2:
        return False
    if left > 1:
        return True
    if n % 2 == 0 and a == 0 and min(rneg, rpos) % 2:
        return False
    if n % 2 and a == 2 and min(lneg, lpos) == 0:
        if rneg == rpos and rneg % 2 == 0:
            return False
    return True


def level_tables(bound):
    """Tabulate ordinary chains, also marking a required terminal state."""
    states = list(product((-1, 1), repeat=2))
    endpoint = (-1, 1)
    zero = (0,)*6

    def merge(*counts):
        return tuple(map(sum, zip(*counts)))

    def one(side, offset):
        j = (0 if side == 1 else 3) + 1 + offset
        return tuple(int(i == j) for i in range(6))

    def close(state):
        u, v = state
        return one(-u*v, 0)

    paths = {(s, close(s)) for s in states}
    pairs = [merge(one(s, -1), one(s, 1)) for s in (-1, 1)]
    doubles = {merge(*two) for two in combinations_with_replacement(pairs, 2)}
    chains = [set()]
    ending = [set()]
    ordinary = [{zero}]
    terminal = [set()]
    for m in range(1, bound+1):
        chains.append({merge(c, close(s)) for s, c in paths})
        ending.append({merge(c, close(s)) for s, c in paths if s == endpoint})
        ordinary.append(set())
        terminal.append(set())
        if m >= 2:
            ordinary[m].update(merge(a, b) for a in ordinary[m-2]
                               for b in doubles)
        for k in range(1, m+1):
            for a in ordinary[m-k]:
                ordinary[m].update(merge(a, b) for b in chains[k])
                terminal[m].update(merge(a, b) for b in ending[k])
        paths = {((w, t), merge(c, one(u*t, t), one(w*v, v)))
                 for (u, v), c in paths for w, t in states}
    return ordinary, terminal


def cut_counts(n, h, tables):
    """Remove the middle interval and test both boundary cases."""
    if h < n-h:
        opposite = cut_counts(n, n-h, tables)
        return {(c, b, a, f, e, d) for a, b, c, d, e, f in opposite}
    e = 2*h-n
    found = set()
    # Case 0 removes the innermost pair. Case 1 keeps that pair,
    # with an identity on the larger place.
    for case, table in enumerate(tables):
        levels = n-h-1+case
        for t in range((e-case)//2+1):
            central = e+2-2*case-2*t
            for a, b, c, d, f, g in table[levels]:
                found.add((a+t, b+central, c+t, d, f, g))
    return found


def mixed_test(n, tables):
    ordinary = mixed_assignments(n)
    cuts = {h: mixed_assignments(n, h) for h in range(1, n)}
    for h, solutions in cuts.items():
        assert cut_counts(n, h, tables) == solutions
    for bars in combinations(range(1, n+6), 5):
        counts = tuple(j-i-1 for i, j in zip((0, *bars), (*bars, n+6)))
        left, right = counts[1], counts[4]
        assert (counts in ordinary) == mixed_criterion(counts), counts
        reflections = sum(counts[3:])
        nonzero = n-left-right
        no_translation = counts[0] + counts[2] == 0
        for h, solutions in cuts.items():
            e = 2*h-n
            if left < abs(e)+(3 if right else 5):
                continue
            expected = reflections % 2 == nonzero % 2 == 0
            if not reflections:
                expected &= counts[0] == counts[2]
            elif not right and no_translation:
                expected &= counts[3] % 2 == 0
            assert (counts in solutions) == expected


def partitions(total, count, start=0):
    if count == 1:
        yield (total,)
        return
    for first in range(start, total // count + 1):
        for rest in partitions(total - first, count - 1, first):
            yield (first, *rest)


def split(steps):
    reachable = {0}
    for d in steps:
        reachable |= {s+d for s in reachable}
    n = len(steps)
    return bool(reachable & {n-1, n, n+1})


def support(n):
    observed = set()
    for p in permutations(range(n)):
        steps = sorted(x + 2 - i for i, x in enumerate(p))
        if steps[0] >= 0:
            observed.add(tuple(steps))
    predicted = {p for p in partitions(2*n, n) if split(p)}
    assert observed == predicted


def signs_table(a):
    """Find a permutation for every state allowed by the rotation bound."""
    data = {}

    def pairing(targets, columns):
        n = len(columns)
        witnesses = []
        for rows in permutations(range(n)):
            choice = tuple(x - y for x, y in zip(targets, rows))
            if set(choice) == set(columns):
                witnesses.append(choice)
        assert len(witnesses) % 2 == 1
        return witnesses[0]

    for starts in combinations(range(2*a), a):
        if any(x > 2*i+1 for i, x in enumerate(starts)):
            continue
        rest = sorted(set(range(2*a+1)) - set(starts), reverse=True)
        shifts = sorted(x - 2*i for i, x in enumerate(starts))
        u = [i + delta for i, delta in enumerate(shifts)]
        v = sorted(set(range(-a, a+1)) - {-x for x in u})
        x = pairing(starts, u)
        y = pairing([2*a-s for s in rest], v)
        f = [None]*(2*a+1)
        for i, s in enumerate(starts):
            f[s] = a + x[i]
        for i, s in enumerate(rest):
            f[s] = a - y[i]
        assert sorted(f) == list(range(2*a+1))
        assert sorted(y-i for i, y in enumerate(f)) == list(range(-a, a+1))
        assert tuple(i for i, y in enumerate(f) if i < y) == starts
        data[starts] = f
    return data


def interval(a, g, table):
    """Check rotation and insertion given one valid cyclic order."""
    m = len(g)
    state = sorted(i + g[i % m] for i in range(-2*a-2, 0)
                   if i + g[i % m] >= 0)
    assert len(state) == a
    for _ in range(m):
        if all(s <= 2*i+1 for i, s in enumerate(state)):
            break
        state = sorted(x-1 for x in [*state, g[0]] if x > 0)
        g = g[1:] + g[:1]
    f = table[tuple(state)]
    p = [None]*(2*a+1+m)
    for x, y in enumerate(f):
        j = a + x - y
        if j < a:
            p[j] = x
        else:
            p[j+m] = x + m
    for i, h in enumerate(g):
        p[a+i] = i + h
    assert sorted(p) == list(range(len(p)))
    assert sorted(y-i for i, y in enumerate(p)) == sorted(
        [*range(-a, a+1)] + [h-a for h in g])


def interval_examples():
    for a in range(1, 6):
        table = signs_table(a)
        for m in range(1, 5):
            for g in product(range(2*a+3), repeat=m):
                if sum(g) != m*a:
                    continue
                if len({(i+h) % m for i, h in enumerate(g)}) == m:
                    interval(a, g, table)


if __name__ == "__main__":
    for n in (2, 4, 6):
        for b in range(1, n, 2):
            signs = [-1]*b + [1]*(n-b)
            parents = [40+i if s == -1 else i for i, s in enumerate(signs)]
            lists = [[8+i+(j+1)*(1+i % 3) for j in range(n)] for i in range(n)]
            moments(signs, parents, lists)
    print("First moments checked for all exceptional sign counts through six")
    for n in range(3, 6):
        for d in range(2, 5):
            column_test(n, d)
    print("Column kernels checked through degree four and five requests")
    tables = level_tables(5)
    for n in range(1, 12):
        mixed_test(n, tables)
    print("Mixed completion and second cuts checked through eleven places")
    for n in range(1, 9):
        support(n)
    print("Displacement criterion checked through eight places")
    interval_examples()
    print("Near-center sign positions, shifted pairings and rotation checked")
