#!/usr/bin/env -S uv run --no-project
"""Construct the star groups in workbook/graceful-star-groups.md."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement

from check_gaps import two_stars


def verify(k, counts, groups):
    """Check the actual labels and lengths, returning direct leaf count."""
    labels = [*groups, *(v for row in groups.values() for v in row)]
    assert sorted(len(row) for row in groups.values()) == sorted(counts)
    assert len(labels) == len(set(labels)) and min(labels) >= k
    assert sorted(labels) == sorted([*groups, *(
        abs(u-v) for u, row in groups.items() for v in row)])
    return max(labels)-k+1-len(labels)


def reflect(k, counts):
    s = len(counts)
    odds = sorted(c//2 for c in counts if c % 2)
    evens = [c//2 for c in counts if not c % 2]
    o = len(odds)
    K = max(k, s, s+o-1)
    if o == s and len(set(odds)) == 1:
        K = max(k, s)
    C = K + sum(odds) + sum(evens)
    groups = {2*C+2*i: [C+i] for i in range(o)}
    t = 0
    for j in range(max(odds, default=0)):
        for i in reversed(range(o)):
            if odds[i] <= j:
                break
            t += 1
            groups[2*C+2*i].extend((C-t, C+t+2*i))
    for d, n in enumerate(evens, 2*o-1):
        groups[2*C+d] = []
        for _ in range(n):
            t += 1
            groups[2*C+d].extend((C-t, C+t+d))
    assert verify(k, counts, groups) == 2*K-k-1
    return groups


def pairs(counts):
    """Return a central offset and pairs in decreasing order."""
    row = Counter(counts)
    mid = [v for v, n in row.items() if n % 2]
    assert len(mid) == 1
    out = {0: mid[0]}
    values = [v for v in row for _ in range(row[v]//2)]
    for i, c in enumerate(sorted(values, reverse=True), 1):
        out[i] = out[-i] = c
    return out


def singletons(b):
    r = b//2
    return {i: 1 for i in range(-r, r+1) if b % 2 or i}


def balanced(t, counts):
    """Assign offsets to counts above one. All other slots take ones."""
    assert t % 2 == 1
    out = {i: 1 for i in range(-(t//2), t//2+1)}
    row = Counter(c-1 for c in counts if c > 1)
    odd = sorted(w for w, n in row.items() if n % 2)
    if len(odd) % 2:
        out[0] += odd.pop()
    for b, c in zip(odd[::2], odd[1::2]):
        out[c], out[-b] = b+1, c+1
    free = (i for i in range(1, t//2+1) if out[i] == out[-i] == 1)
    for w in sorted(row, reverse=True):
        for _ in range(row[w]//2):
            j = next(free)
            out[j] = out[-j] = w+1
    assert sum(i*n for i, n in out.items()) == 0
    return out


@cache
def witness(items):
    """Find a small explicit permutation using the specified displacements."""
    offsets = dict(items)
    v = sum(offsets.values())
    if all(offsets.get(i, 0) == offsets.get(-i, 0) for i in offsets):
        used = [i for i in offsets if i > 0]
        p = list(range(offsets.get(0, 0)))
        for j in range(max(offsets.values())):
            active = [i for i in used if offsets[i] > j]
            if sorted(active) != list(range(1, len(active)+1)):
                break
            n, a = 2*len(active), len(p)
            p.extend(a+(2*i % (n+1))-1 for i in range(1, n+1))
        else:
            return tuple(p)
    # This part only handles the small asymmetric last blocks in the checks.
    assert sorted(offsets) == list(range(min(offsets), max(offsets)+1))
    assert min(offsets) == -max(offsets)
    assert sum(d*n for d, n in items) == 0
    p, free = [None]*v, set(range(v))

    def match(i):
        if i == v:
            return True
        for d in sorted(offsets, key=lambda x: -abs(x)):
            j = i+d
            if j in free and offsets[d]:
                p[i] = j
                free.remove(j)
                offsets[d] -= 1
                if match(i+1):
                    return True
                offsets[d] += 1
                free.add(j)
        return False

    assert match(0)
    return tuple(p)


def apply(k, counts, K, d, p, q, blocks):
    """High is True. A negative move uses a reverse step at the middle."""
    up = K+d+p-q
    assert up >= 0 and p+q >= len(counts)
    direct = K-k+p+q-len(counts)+up
    N = k+len(counts)+sum(counts)+direct-1
    groups = defaultdict(list)
    a, b = K+p, N-q-up
    l, h = a, b
    for high, row in blocks:
        x, y = a-l, N-a-h
        if row is None:
            groups[N-y if high else x].append(b if high else a)
            a += not high
            b -= high
            l += 1
            continue
        perm = witness(tuple(sorted(row.items())))
        assert sorted(perm) == list(range(len(perm)))
        assert Counter(j-i for i, j in enumerate(perm)) == row
        for i, j in enumerate(perm):
            label, length = (a+i if high else b-i), h-j
            parent = label+length if high else label-length
            assert (N-q < parent <= N) if high else (K <= parent < K+p)
            groups[parent].append(label)
        if high:
            a += len(perm)
        else:
            b -= len(perm)
        h -= len(perm)
    assert a == b+1 and l == h+1
    cost = verify(k, counts, groups)
    assert cost <= direct <= (9*(k-1) if k >= 2 else 3)
    return dict(groups)


def middle(high, count, net):
    assert 0 < net <= count and not (count-net) % 2
    return ([(high, {0: 1}), (high, None)]*((count-net)//2)
            + [(high, {0: net})])


def finish(high, rest):
    rest = sorted(rest, key=lambda c: c % 2, reverse=True)
    forward, back = [], []
    for c in rest:
        if c % 2:
            forward += middle(high, c, 1)
        else:
            forward += middle(high, c-1, 1)
            back.append((high, None))
        high = not high
    return forward + back[::-1]


def reverse_start(k, counts):
    s, C = len(counts), max(counts)
    if C >= k:
        K = k+(C-k) % 2
        rest = list(counts)
        rest.remove(C)
        blocks = middle(True, C, K) + finish(False, rest)
        return "large", apply(k, counts, K, 0, s//2, s-s//2, blocks)
    if C == 1:
        return None
    row = Counter(counts)
    row[C] -= 1
    extra = [v for v in row if v > 1 and row[v] % 2]
    pool = sorted((row-Counter(extra)).elements(), reverse=True)
    a, d = 0, C-1
    data = [(1, {0: C})]
    while True:
        t = min(2*d+1, (k+a)//2*2+1)
        chunk, pool = pool[:t], pool[t:]
        assert len(chunk) == t
        offsets = pairs(chunk)
        if sum(chunk) >= k+a:
            while sum(offsets.values())-2*offsets[max(offsets)] >= k+a:
                r = max(offsets)
                extra.extend((offsets.pop(r), offsets.pop(-r)))
            K = sum(offsets.values())-a
            assert k <= K <= 3*k-3
            data.append((2*d+1, offsets))
            data.reverse()
            rest = pool + extra
            p = sum(t for t, _ in data[1::2])
            q = sum(t for t, _ in data[::2])
            p += (len(rest)+len(data) % 2)//2
            q += (len(rest)+1-len(data) % 2)//2
            blocks = [(not (i % 2), z) for i, (_, z) in enumerate(data)]
            blocks += finish(not (len(data) % 2), rest)
            return "backwards", apply(k, counts, K, d, p, q, blocks)
        assert t == 2*d+1
        if 1 in chunk:
            return None
        data.append((t, offsets))
        a, d = d, sum(chunk)-1-a

def last_groups(k, counts):
    s, A = len(counts), (k-2)//2
    sizes = [c for c in counts if c > 1]
    assert max(counts)-1 <= A
    assert len(sizes)+sum(v % 2 for v in Counter(sizes).values()) <= k-2
    J = max(k, 3*A+2)
    W = 2*J-1
    if s < 3*W-1:
        t = max(t for t in range(1, s, 2) if s-t >= k+t//2)
        b = s-t
        K, d = b-t//2, b//2
        assert t >= 2*A+1
        blocks = [(True, singletons(b)), (False, balanced(t, sizes))]
        return "two", apply(k, counts, K, d, t, 2*d+1, blocks)
    n, r = s//W-1, W+s % W
    if r <= 2*W-2:
        t = next(t for t in range(2*A+1, W+1, 2)
                 if J+t//2 <= r-t <= W)
        b = r-t
        Q, P = J+b//2, b-J+(t+1)//2
        final = [(True, singletons(b)), (False, balanced(t, sizes))]
        kind = "full"
    elif not sizes:
        Q = P = W
        final = [(True, singletons(W)), (False, singletons(W-1))]
        kind = "even"
    else:
        n -= 1
        c = sizes.pop()
        e = 1+c % 2
        Q, P = 2*W, W+e+1
        final = middle(True, c, e+1)
        final += [(True, singletons(W-1)), (False, singletons(W+1)),
                  (True, balanced(W-2, sizes))]
        kind = "three"
    q = (n+1)//2*W + (P if n % 2 else Q)
    p = n//2*W + (Q if n % 2 else P)
    blocks = [(not (i % 2), singletons(W)) for i in range(n)]
    blocks += [(high ^ bool(n % 2), row) for high, row in final]
    return kind, apply(k, counts, J, J-1, p, q, blocks)


def construct(k, counts):
    if k >= 2 and 2*len(counts) < 5*(k-1) and max(counts) < k:
        return "reflection", reflect(k, counts)
    return reverse_start(k, counts) or last_groups(k, counts)


def tip(groups, k, a, b, h):
    """Attach the new vertices in the old order and test all differences."""
    edges, x, gap = two_stars(a, b, h)
    if x >= gap:
        m = len(edges)
        edges = [(m-u, m-v) for u, v in edges]
        x, gap = m-x, m+1-gap
    assert gap-x == k
    N = max([*groups, *(v for row in groups.values() for v in row)])
    width = N-k+1
    old = lambda u: u if u < gap else u+width
    full = [(old(u), old(v)) for u, v in edges]
    new = {v: u for u, row in groups.items() for v in row}
    full.extend((x+new.get(i, 0), x+i) for i in range(k, N+1))
    assert sorted(abs(u-v) for u, v in full) == list(range(1, len(full)+1))


if __name__ == "__main__":
    totals = Counter()
    for counts in ([1, 3, 5, 7], [7, 7, 7], [2, 4, 2], [2, 5, 3, 2, 8]):
        for k in (1, 2, 3, 13):
            reflect(k, counts)
    for k in range(1, 8):
        for s in range(1, 6):
            for counts in combinations_with_replacement(range(1, 7), s):
                kind, data = construct(k, counts)
                assert verify(k, counts, data) <= (9*(k-1) if k >= 2 else 3)
                totals[kind] += 1
    for k in range(2, 11):
        W = 2*max(k, 3*((k-2)//2)+2)-1
        for s in ((5*(k-1)+1)//2, 2*W-1, 3*W-1, 4*W-1, 5*W+1):
            for row in ([], [2], [3], [2, 3], [4, 2, 2], [2, 4, 4, 5]):
                counts = row + [1]*(s-len(row))
                kind, _ = construct(k, counts)
                totals[kind] += 1
            for row in ([2], [2, 2, 3, 3], [3, 4, 5, 6]):
                kind, _ = construct(k, (row*s)[:s])
                totals[kind] += 1
    assert set(totals) == {"reflection", "large", "backwards", "two",
                           "full", "even", "three"}
    for h in range(3, 12):
        _, x, g = two_stars(2, 1, h)
        k = g-x if x < g else x+1-g
        for counts in ([1]*15, [2, 2, 1, 1, 2, 2], [5, 3, 11, 4]):
            tip(construct(k, counts)[1], k, 2, 1, h)
    print("Star groups:", dict(totals))
