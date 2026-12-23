"""A fixed number of Jones coefficients after the state-circle bound.

See workbook/jones-coefficient-algorithm.md. The input is a list of
consistently oriented boundary words of a plane checkerboard subgraph,
and the set of bands present in that subgraph. Each edge label occurs
twice. For examples run check_state_coefficients.py with uv.
"""

from collections import defaultdict
from functools import cache
from itertools import combinations
from math import prod


def independence(word, activity=-1, modulus=None):
    """Count noninterlacing subsets of pairs by their cardinality."""
    mate = {}
    first = {}
    for i, e in enumerate(word):
        if e in first:
            mate[first[e]] = i
        else:
            first[e] = i
    # The base case for an empty interval [i, i) is one.
    n = len(word)
    table = [[1]*(n+1) for _ in range(n+1)]
    for i in range(n-1, -1, -1):
        j = mate.get(i, n)
        for end in range(i+1, n+1):
            value = table[i+1][end]
            if j < end:
                value += activity * table[i+1][j] * table[j+1][end]
            table[i][end] = value if modulus is None else value % modulus
    return table[0][n]


def switch(words, edges):
    """Switch some labeled pairs and return the resulting cyclic words."""
    successor = {}
    marked = {}
    for i, word in enumerate(words):
        for j, e in enumerate(word):
            successor[i, j] = i, (j+1) % len(word)
            if e in edges:
                if e in marked:
                    x = marked.pop(e)
                    here = i, j
                    nxt = successor[x]
                    successor[x] = successor[here]
                    successor[here] = nxt
                else:
                    marked[e] = i, j
    assert not marked
    result = []
    while successor:
        key = next(iter(successor))
        line = []
        while key in successor:
            i, j = key
            line.append(words[i][j])
            key = successor.pop(key)
        result.append(line)
    return result


def trees(words):
    """Greedy tree choices, each with the optional later joins retained."""
    ends = defaultdict(list)
    for i, word in enumerate(words):
        for e in word:
            ends[e].append(i)
    joins = sorted(e for e, pair in ends.items()
                   if len(pair) == 2 and pair[0] != pair[1])
    loops = {e for e, pair in ends.items()
             if len(pair) == 2 and pair[0] == pair[1]}
    for tree in combinations(joins, len(words)-1):
        roots = list(range(len(words)))
        keep = loops.copy()
        for e in joins:
            u, v = (roots[i] for i in ends[e])
            if e in tree:
                if u == v:
                    break
                roots = [u if x == v else x for x in roots]
            elif u == v:
                keep.add(e)
        else:
            if not tree:
                word, = words
            else:
                word, = switch(words, tree)
            yield [e for e in word if e in keep]


def bases(word, genus):
    """Greedy row bases of size 2*genus and optional chords after surgery."""
    if genus == 0:
        yield word
        return
    ends = defaultdict(list)
    for i, e in enumerate(word):
        ends[e].append(i)
    for basis in combinations(sorted(ends), 2*genus):
        circles = switch([word], basis)
        if len(circles) != 1:
            continue  # Singular principal submatrix.
        merged, = circles
        # A remaining chord x interlaces basis chord b *after* surgery
        # exactly when the coordinate at b of the old row x is one.
        # Equivalently, replacing b by x still gives a nonsingular basis.
        reject = set(basis)
        for b in basis:
            i = merged.index(b)
            j = merged.index(b, i+1)
            odd = set()
            for x in merged[i+1:j]:
                odd.symmetric_difference_update([x])
            reject.update(x for x in odd if x < b)
        yield [x for x in merged if x not in reject]


def local(words, depth, base):
    """Evaluate P_W(z)/z^(|W|-1) at base through the given extra depth."""
    modulus = base**(depth+1)
    total = 0
    for row in trees(words):
        for genus in range(depth+1):
            for reduced in bases(row, genus):
                total += (-base)**genus * independence(
                    reduced, base-1, modulus)
    return total % modulus


def pfaffian(a):
    """Fraction-free skew elimination, overwriting the matrix."""
    sign = pivot = 1
    n = len(a)
    for k in range(0, n, 2):
        j = next((j for j in range(k+1, n) if a[k][j]), None)
        if j is None:
            return 0
        if j != k+1:
            sign *= -1
            a[j], a[k+1] = a[k+1], a[j]
            for row in a:
                row[j], row[k+1] = row[k+1], row[j]
        p = a[k][k+1]
        for i in range(k+2, n):
            for j in range(i+1, n):
                z = (p*a[i][j] - a[k][i]*a[k+1][j]
                     + a[k][j]*a[k+1][i])
                a[i][j], rem = divmod(z, pivot)
                assert not rem
                a[j][i] = -a[i][j]
        pivot = p
    return sign * pivot


def orientation(neighbors):
    """Orient each face oddly, except possibly one face per component."""
    # Use the supplied plane rotation system. Each dart borders one face.
    step = {(w, v): (v, row[i-1])
            for v, row in neighbors.items() for i, w in enumerate(row)}
    face = {}
    count = 0
    for start in step:
        if start in face:
            continue
        e = start
        while e not in face:
            face[e] = count
            e = step[e]
        count += 1

    dual = [[] for _ in range(count)]
    odd = [0]*count
    arrows = set()
    for u, v in step:
        if u < v:
            arrows.add((u, v))
            f, g = face[u, v], face[v, u]
            dual[f].append((g, (u, v)))
            dual[g].append((f, (u, v)))
            odd[f] ^= 1

    seen = set()
    for start in range(count):
        if start in seen:
            continue
        seen.add(start)
        order = [start]
        tree = []
        for f in order:
            for g, edge in dual[f]:
                if g not in seen:
                    seen.add(g)
                    order.append(g)
                    tree.append((f, g, edge))
        for f, g, edge in reversed(tree):
            if not odd[g]:
                arrows.remove(edge)
                arrows.add(edge[::-1])
                odd[f] ^= 1
    return arrows


def matching(neighbors, weight):
    """Signed edge weights, ordinary sum over all perfect matchings."""
    n = len(neighbors)
    if n % 2 or any(not row for row in neighbors.values()):
        return 0
    index = {v: i for i, v in enumerate(neighbors)}
    ones = [[0]*n for _ in range(n)]
    values = [[0]*n for _ in range(n)]
    for u, v in orientation(neighbors):
        i, j = index[u], index[v]
        ones[i][j], ones[j][i] = 1, -1
        w = weight(u, v)
        values[i][j], values[j][i] = w, -w
    scale = pfaffian(ones)
    if not scale:
        return 0
    return pfaffian(values) * (1 if scale > 0 else -1)


def rotation(words, bands):
    """Contract the circles, keeping one edge per adjacent pair."""
    ends = defaultdict(list)
    for i, row in enumerate(words):
        for x in row:
            ends[x].append(i)
    keep = {}
    for x, pair in sorted(ends.items()):
        u, v = pair
        if u != v:
            keep.setdefault((u, v), x)
    labels = {x: u+v for (u, v), x in keep.items()}
    result = {}
    for i, row in enumerate(words):
        # Cut the oriented circle just before the start of its word.
        order = ([x for x in row if x not in bands] +
                 [x for x in reversed(row) if x in bands])
        result[i] = [labels[x]-i for x in order if x in labels]
    return result


def prefix(words, bands, depth=1):
    """Return the forced zero count ceil(m/2) and depth+1 coefficients.

    Each mark has a unique integer label repeated twice. Follow every
    boundary circle in the same surface orientation. The optional bands
    used for this state form the set 'bands'. The first coefficient
    returned may itself vanish.
    """
    assert words and depth >= 0
    graph = rotation(words, bands)
    bad = frozenset(i for i, word in enumerate(words) if not independence(word))
    good = frozenset(graph) - bad
    start = (len(bad)+1)//2
    limit = 2*(start + depth) - len(bad)

    # Substituting a large power of two for z packs the coefficients.
    # There are 2^n states, and each contributes norm at most 2^(c+n).
    base = 1 << (2 + len(words) + sum(map(len, words)))
    modulus = base**(depth+1)

    @cache
    def block(group):
        shift = int(len(group) == 1 and group <= bad)
        value = local([words[v] for v in sorted(group)], depth+shift, base)
        assert not shift or value % base == 0
        return value // base**shift

    @cache
    def pairs(remaining):
        neighbors = {v: [w for w in graph[v] if w in remaining]
                     for v in remaining}
        return matching(neighbors, lambda i, j: block(frozenset([i, j])))

    # A good singleton or a pair of bad circles has zero excess.
    # List only connected blocks of positive excess within the budget.
    layer = {frozenset([i]) for i in graph}
    choices = []
    for size in range(1, limit+3):
        for group in layer:
            cost = size-1 + int(size == 1 and group <= bad)
            extra = 2*cost - len(bad & group)
            if 0 < extra <= limit:
                value = block(group)
                if value:
                    choices.append((group, extra, value))
        if size < limit+2:
            layer = {group | {w} for group in layer for v in group
                     for w in graph[v] if w not in group}

    def visit(next_index, used, excess, count, value):
        total = 0
        left = bad - used
        if len(left) % 2 == 0:
            others = good - used
            blocks = count + len(others) + len(left)//2
            shift = (len(bad)+excess)//2 - start
            singles = prod(block(frozenset([v])) for v in others)
            total = (value * base**shift * pow(1-base, blocks-1, modulus)
                     * pairs(left) * singles)
        if excess < limit:
            for i in range(next_index, len(choices)):
                group, extra, weight = choices[i]
                if excess+extra <= limit and not used & group:
                    total += visit(i+1, used | group, excess+extra, count+1,
                                   value * weight % modulus)
        return total % modulus

    number = visit(0, frozenset(), 0, 0, 1)
    result = []
    for _ in range(depth+1):
        number, digit = divmod(number + base//2, base)
        result.append(digit - base//2)
    return start, tuple(result)


def unknot_term(words):
    """Required (index, coefficient) in the all-A normalization for V = 1.

    Trace the crossing permutation. Return None for a multi-component link.
    For the all-B state this computes the analogous term on the mirror.
    """
    successor = {}
    mate = {}
    sites = {}
    for row in words:
        start = len(successor)
        for k, x in enumerate(row):
            i = start + k
            successor[i] = start + (k+1) % len(row)
            if x in sites:
                mate[i], mate[sites[x]] = sites[x], i
            else:
                sites[x] = i
    if not successor:
        return (0, 1) if len(words) == 1 else None
    if any(not row for row in words):
        return None

    # Identify an arc by the mark where it ends in the boundary orientation.
    # An actual crossing connects two incoming or two outgoing half-arcs.
    pred = {j: i for i, j in successor.items()}
    direction = {}
    i, sign = 0, 1
    while i not in direction:
        direction[i] = sign
        i = mate[i] if sign == 1 else successor[mate[pred[i]]]
        sign = -sign
    if len(direction) != len(successor):
        return None
    # A positive crossing has the oriented smoothing in the A state.
    w = sum(direction[i] * direction[successor[i]] for i in sites.values())
    power, rem = divmod(len(sites) + 2*len(words) - 2 - 3*w, 4)
    assert rem == 0
    return power, -1 if (w + len(words) - 1 + power) % 2 else 1


def excludes_one(words, bands, depth=1):
    """A True result certifies V != 1. False means inconclusive."""
    term = unknot_term(words)
    if term is None:
        raise ValueError("expected a knot")
    power, sign = term
    start, window = prefix(words, bands, depth)
    return power < start or any(
        x != (sign if j == power else 0)
        for j, x in enumerate(window, start))
