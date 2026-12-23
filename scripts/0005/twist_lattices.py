"""Integer affine solutions of a Laurent polynomial identity in one variable.

See workbook/jones-braid-powers.md. A term (a, c) stands for c*q^a with
a = (u_1, ..., u_n, b) encoding the exponent u.v + b. Use via uv with
Python 3.12 or later. All arithmetic here is integral.
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement, groupby, permutations
from math import comb, gcd, lcm, prod, sumprod


def loop_polynomials(s, circles):
    """Subset coefficients from a table of loop counts. See (1)."""
    masks = range(1 << s)
    degrees = [s - m.bit_count() + circles[m] for m in masks]
    p = min(degrees)
    coefficients = []
    for degree in degrees:
        r = degree - p
        assert r % 2 == 0
        # d^r = (-q)^(-r/2) (1-q)^r.
        coefficients.append(Counter({
            i-r//2: (-1 if (i-r//2) % 2 else 1) * comb(r, i)
            for i in range(r+1)
        }))
    for i in range(s):
        for m in masks:
            if not m >> i & 1:
                coefficients[m].subtract(coefficients[m | (1 << i)])
    return coefficients, s + 1 - p


def equation(loops, powers, shift, sign):
    """Expand the subset sum and subtract (-1)^sign q^(-shift) (1-q)^h."""
    coefficients, h = loops
    poly = Counter()
    for m, terms in enumerate(coefficients):
        a = tuple(sum(x for i, x in enumerate(column) if m >> i & 1)
                  for column in zip(*powers))
        for j, c in terms.items():
            poly[a[:-1] + (j + a[-1],)] += c
    for i in range(h+1):
        e = tuple(-x for x in shift[:-1]) + (i - shift[-1],)
        poly[e] -= (-1 if (i+sign) % 2 else 1) * comb(h, i)
    return [(a, c) for a, c in poly.items() if c]


def value(a, v):
    return sumprod(a[:-1], v) + a[-1]


def primitive(row):
    divisor = gcd(*row)
    if not divisor:
        return tuple(row)
    if next(x for x in row if x) < 0:
        divisor = -divisor
    return tuple(x // divisor for x in row)


def eliminate(row, matrix):
    """Reduce a single equation modulo the pivot rows."""
    for i, p in matrix.items():
        if row[i]:
            row = primitive([x*p[i] - y*row[i] for x, y in zip(row, p)])
    return row


def echelon(rows, previous=None):
    """Reduced row echelon form with primitive integer pivot rows."""
    matrix = dict(previous or {})
    for row in rows:
        row = eliminate(row, matrix)
        if not any(row):
            continue
        k = next(i for i, x in enumerate(row) if x)
        if k == len(row) - 1:
            return None
        p = primitive(row)
        for j, r in matrix.items():
            if r[k]:
                matrix[j] = primitive([x*p[k] - y*r[k] for x, y in zip(r, p)])
        matrix[k] = p
    return matrix


def walsh(vector):
    """In place, compute all sums with signs (-1)^(mask dot bits)."""
    step = 1
    while step < len(vector):
        for start in range(0, len(vector), 2*step):
            for i in range(start, start + step):
                a, b = vector[i], vector[i + step]
                vector[i], vector[i + step] = a + b, a - b
        step *= 2


def residues(terms, modulus, allowed):
    """Lift v mod m to v + m*bits mod 2m, testing q^m = -1."""
    n = len(terms[0][0]) - 1
    shift = sum(abs(c) for a, c in terms).bit_length() + 1
    bits = [tuple((j >> k) & 1 for k in range(n)) for j in range(1 << n)]

    def lift(m):
        if m == 1:
            yield (0,) * n
            return
        half = m // 2
        # At B = 2^shift modulo B^half + 1, powers only depend on the
        # exponent modulo m. Collect terms with the same linear part.
        divisor = (1 << (shift*half)) + 1
        columns = defaultdict(int)
        for a, c in terms:
            columns[a[:-1]] += c << ((a[-1] % m) * shift)
        data = [(u, sum((x & 1) << i for i, x in enumerate(u)), c % divisor)
                for u, c in columns.items() if c % divisor]
        for v in lift(half):
            vector = [0] * len(bits)
            for u, mask, c in data:
                vector[mask] += c << ((sumprod(u, v) % m) * shift)
            walsh(vector)
            for j, residue in enumerate(vector):
                if residue % divisor == 0:
                    r = tuple(x + half*y for x, y in zip(v, bits[j]))
                    if m != 2 or allowed(r):
                        yield r

    assert modulus >= 2 and modulus & (modulus - 1) == 0
    yield from lift(modulus)


def moments(terms):
    """Pack the coefficient and the entire first moment into one integer."""
    bound = sum(abs(c)*(1 + sum(map(abs, a))) for a, c in terms)
    base = 2*bound + 1
    data = []
    for a, c in terms:
        z = sum(x * base**i for i, x in enumerate((1,) + a))
        data.append((a[:-1], a[-1], c*z))

    def equations(v, modulus):
        buckets = [0] * modulus
        for u, b, z in data:
            buckets[(sumprod(u, v) + b) % modulus] += z
        rows = []
        for z in buckets:
            if not z:
                continue
            if z % base:  # Nonzero sum of coefficients.
                return None
            z //= base
            row = []
            for i in range(len(v) + 1):
                z, x = divmod(z + bound, base)
                row.append(x - bound)
            assert not z
            rows.append(tuple(row))
        return rows

    return equations


def columns(n, degree):
    return list(combinations_with_replacement(range(n), degree))


def higher_moments(terms, cols, modulus):
    """Compute all the coefficients of the degree-r moment in each bucket.

    Use the symmetric tensor convention. The entry for indices I is the
    coefficient of X^I divided by the number of distinct orderings of I.
    As in twist_lattices.moments, pack a whole row into a single integer.
    """
    degree = len(cols[0])
    bound = sum(abs(c)*max(map(abs, a))**degree for a, c in terms)
    base = 1 << (2*bound).bit_length()
    scales = [base**i for i in range(len(cols))]
    data = []
    for a, c in terms:
        tensor = [prod(a[i] for i in col) for col in cols]
        data.append((a[:-1], a[-1], c*sumprod(tensor, scales)))

    def get(v):
        buckets = [0]*modulus
        for u, b, z in data:
            buckets[(sumprod(u, v) + b) % modulus] += z
        for z in buckets:
            if not z:
                continue
            row = []
            for _ in cols:
                z, x = divmod(z+bound, base)
                row.append(x-bound)
            assert not z
            yield tuple(row)

    return get


def forbidden_products(excluded, cols):
    """Symmetrize products of nonvanishing forms, scaled by degree!."""
    degree = len(cols[0])
    perms = list(permutations(range(degree)))
    for forms in combinations_with_replacement(excluded, degree):
        yield tuple(sum(prod(forms[i][j] for i, j in zip(p, col))
                        for p in perms) for col in cols)


def multiply_rows(matrix, old, cols, n):
    """Multiply previous equations by each coordinate, up to common scale."""
    indices = {c: j for j, c in enumerate(old)}
    for i in range(n):
        select = []
        for c in cols:
            if i in c:
                j = c.index(i)
                select.append((indices[c[:j] + c[j+1:]], c.count(i)))
            else:
                select.append((0, 0))
        for row in matrix.values():
            yield tuple(row[k]*factor for k, factor in select)


def prune(terms, excluded, points, modulus):
    """Products of excluded forms and sums of their squares cannot vanish."""
    assert excluded
    n = len(points[0]) + 1
    forbidden = set(map(primitive, excluded)) | {(0,)*(n-1) + (1,)}
    old, left = [], {v: {} for v in points}
    for degree in (2, 3, 4):
        if not left:
            break
        cols = columns(n, degree)
        rows = higher_moments(terms, cols, modulus)
        checks = list(forbidden_products(sorted(forbidden), cols))
        if degree == 2:
            checks.append(tuple(sum(p[i]*p[j] for p in excluded)
                                for i, j in cols))

        def impossible(matrix):
            return matrix is None or any(not any(eliminate(p, matrix))
                                         for p in checks)

        for v in list(left):
            matrix = echelon(rows(v))
            if impossible(matrix):
                del left[v]
                continue
            if left[v]:
                extra = multiply_rows(left[v], old, cols, n)
                matrix = echelon(extra, matrix)
                if impossible(matrix):
                    del left[v]
                    continue
            left[v] = matrix
        old = cols
    return list(left)


def hard_residues(terms, excluded, points, modulus):
    """Try moments through degree four before an expensive branch search."""
    equations = moments(terms)
    for v in points:
        rows = equations(v, modulus)
        if rows is None:
            continue
        matrix = echelon(rows)
        if matrix is None:
            continue
        if not all(a[i] == 1 for i, a in matrix.items()):
            yield v
            continue

        # Retain only exclusions that are possible in this residue class.
        # Testing fewer products affects efficiency but never completeness.
        relevant = [r for r in excluded if value(r, v) % modulus == 0]
        if not relevant:
            yield v
            continue
        smaller = parametrize(matrix.values(), relevant)
        if any(not any(a) for a in smaller):
            continue
        free = tuple(x for i, x in enumerate(v) if i not in matrix)
        support = Counter()
        exponents = parametrize(matrix.values(), [a for a, c in terms])
        for a, (_, c) in zip(exponents, terms):
            support[a] += c
        reduced = [(a, c) for a, c in support.items() if c]
        if not reduced or prune(reduced, smaller, [free], modulus):
            yield v


def restrict(buckets, matrix):
    """Substitute the pivot variables and clear all denominators at once."""
    d = lcm(*(p[i] for i, p in matrix.items()))
    pivots = {i: [(j, x*d//p[i]) for j, x in enumerate(p) if x]
              for i, p in matrix.items()}
    reduced = []
    for bucket in buckets:
        sums = defaultdict(int)
        for a, c in bucket:
            e = [d*x for x in a]
            for i, p in pivots.items():
                if a[i]:
                    for j, x in p:
                        e[j] -= x*a[i]
            sums[tuple(e)] += c
        new = [(a, c) for a, c in sums.items() if c]
        if new:
            reduced.append(new)
    return reduced


def solve(terms, modulus, allowed, excluded, candidates=None, initial=()):
    """Cover all solutions of the initial equations satisfying allowed(v
    mod 2) and avoiding the excluded hyperplanes. Returned spaces can also
    contain other points. Every space satisfies the Laurent identity.
    """
    equations = moments(terms)
    solutions = set()

    def search(buckets, matrix, rows):
        if rows:
            pivots = echelon(rows)
            if pivots is None:
                return
            matrix = echelon(pivots.values(), matrix) if matrix else pivots
            if matrix is None:
                return
            if any(value(a, v) % (modulus*gcd(*a[:-1]))
                   for a in matrix.values()):
                return
            key = tuple(matrix[i] for i in sorted(matrix))
            if key in solutions or key in seen:
                return
            seen.add(key)
            if any(not any(eliminate(a, matrix)) for a in excluded):
                return
        if buckets is None:
            groups = defaultdict(list)
            for a, c in terms:
                groups[value(a, v) % modulus].append((a, c))
            buckets = list(groups.values())
        if rows:
            buckets = restrict(buckets, pivots)
            if not buckets:
                solutions.add(key)
                return
        if len(matrix) == len(v):
            return

        # A surviving term must meet one with opposite sign. Keep the
        # original buckets separate even after scaling all the exponents.
        bucket = min(buckets, key=len)
        pos = [a for a, c in bucket if c > 0]
        neg = [a for a, c in bucket if c < 0]
        assert pos and neg
        if len(pos) < len(neg):
            pos, neg = neg, pos
        for row in {primitive([x-y for x, y in zip(pos[0], a)]) for a in neg}:
            assert any(row)
            search(buckets, matrix, [row])

    count = 0
    if candidates is None:
        candidates = residues(terms, modulus, allowed)
    for v in candidates:
        count += 1
        rows = equations(v, modulus)
        if rows is not None:
            seen = set()
            rows.extend(initial)
            search(None, {}, rows)
    return count, solutions


def maximal(solutions):
    """Discard systems contained in a previously found larger space."""
    keep, probes = [], []
    for _, group in groupby(sorted(solutions, key=len), key=len):
        larger = probes.copy()
        for rows in group:
            matrix = echelon(rows)
            if larger:
                # Test a point of this space against a linear combination
                # of the other equations before testing full containment.
                # Clear the common denominator, including the last entry.
                point = [5**j for j in range(len(rows[0])-1)] + [1]
                for i in matrix:
                    point[i] = 0
                d = lcm(*(a[i] for i, a in matrix.items()))
                witness = [x*d for x in point]
                for i, a in matrix.items():
                    witness[i] = -(d//a[i])*sumprod(a, point)
                if any(not sumprod(witness, probe)
                       and all(not any(eliminate(a, matrix)) for a in other)
                       for other, probe in larger):
                    continue
            keep.append(rows)
            if not rows:
                return keep
            probes.append((rows, tuple(sum(7**i*x for i, x in enumerate(col))
                                       for col in zip(*rows))))
    return keep


def parametrize(rows, forms):
    """Evaluate the given affine forms on the integer solution space."""
    matrix = echelon(rows)
    assert all(p[i] == 1 for i, p in matrix.items())
    free = [j for j in range(len(forms[0])) if j not in matrix]
    return tuple(tuple(a[j] - sum(a[i]*p[j] for i, p in matrix.items())
                       for j in free) for a in forms)


def verify(rows, terms):
    """Recheck the identity on the entire space, without any modulus."""
    exponents = parametrize(rows, [a for a, c in terms])
    combined = Counter()
    for a, (_, c) in zip(exponents, terms, strict=True):
        combined[a] += c
    assert not any(combined.values())


def capping_test(s, circles):
    """Determine possible fixed sites for a line through a given diagram.

    Use only graphs on at most three end circles, which are automatically
    series-parallel. Return None when the graph test does not apply.
    See workbook/jones-end-graph.md.
    """
    full = (1 << s) - 1
    counts = [circles[full ^ mask] for mask in range(1 << s)]
    p = counts[0]
    if p > 3:
        return None
    # A subgraph is connected iff some subset of its sites, changed
    # from caps to straight strands, leaves just one circle. A spanning
    # tree always achieves this. Test deletion of any one or two edges.
    single = [i for i, n in enumerate(counts) if n == 1]
    for i in range(s):
        for j in range(i+1):
            omit = (1 << i) | (1 << j)
            if all(mask & omit for mask in single):
                return None

    @cache
    def monomials(mask):
        subsets = [j for j in range(mask+1) if not j & ~mask]
        k = min(counts[j] for j in subsets)
        for_one = [j for j in subsets if counts[j] == k]
        return [((-1)**((j.bit_count()+k-p)//2),
                 [i for i in range(s) if (mask ^ j) >> i & 1])
                for j in for_one]

    def branches(terms, excluded, v, modulus):
        # The first s exclusions are the individual nonzero powers.
        powers = excluded[:s]
        assert len(powers) == s
        u = [x if 2*x <= modulus else x-modulus for x in v]
        a = [value(r, u) for r in powers]
        allowed = sum(1 << i for i, x in enumerate(a) if x)
        if allowed == full:
            return None
        degrees = {value(r, u) for r, c in terms}
        if len(degrees) != len({x % modulus for x in degrees}):
            return None

        # Exponents coinciding at a solution also agree at u, hence on
        # the entire line through u. A zero site at u cannot stay fixed
        # since we seek solutions with no zero power. The fixed subgraph
        # must have C_F = 0. A subset with this property suffices here.
        masks = []
        for mask in range(1, allowed+1):
            if mask & ~allowed or any(mask & b == b for b in masks):
                continue
            det = sum(c*prod(a[i] for i in indices)
                      for c, indices in monomials(mask))
            if not det:
                masks.append(mask)
        return [[r[:-1]+(r[-1]-a[i],) for i, r in enumerate(powers)
                 if mask >> i & 1] for mask in masks]

    return branches
