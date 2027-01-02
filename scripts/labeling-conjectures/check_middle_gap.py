#!/usr/bin/env -S uv run --no-project
"""Terminal placements with a single zero. See graceful-middle-gap.md."""

from collections import Counter
from itertools import product

from check_mixed_centers import finish
from check_slot_residues import append, assign, check, columns
from check_slot_terminal import parity, terminal


SHORT = [
    (1, [-1, -2, 1, 4], [4, -3]),
    (1, [-1, -2, 1], [1, -3]),
    (1, [-1, -2, 2, 3], [4, -3]),
    (1, [-1, -2, 2], [2, -3]),
    (1, [-2, -1, 3], [3, -3]),
    (1, [-3, -2, 3, 6], [4, -1]),
    (2, [-1, -2, 1, 4, 3], [5, -3]),
    (2, [-1, -2, 1, 4], [4, -3]),
    (2, [-2, -3, 1, 5], [-1, 1]),
    (3, [-1, -2, 2, 1, 5], [5, -3]),
    (3, [-1, -3, -2, 4, 8], [2, 1]),
    (3, [-1, -3, -2, 6, 6], [2, 1]),
    (3, [-2, -3, 1, 2, 7], [-1]),
    (3, [-3, 1, -2, 2, 8, 5], [6, -1]),
    (4, [-1, -2, -3, 1, 6, 10], [2, 3]),
    (5, [-2, 1, -1, 2, 1, 4, 3, 6], [2, -3]),
    (5, [-2, 1, -3, 2, 3, 4, 9], [-1]),
]

WHOLE = {
    (0, 2): ([-2, 1], [2, -3, -1]),
    (0, 4): ([-1, 2, -2, 3], [4, 1, -3]),
    (0, 6): ([-1, 2, 1, -2, 4, 5], [6, 3, -3]),
    (1, 2): ([-2, 1, -1, 2], [2, -3, 1]),
    (1, 4): ([-1, 2, 1, -2, 1, 4], [3, 2, -3]),
    (1, 6): ([-1, 2, 1, 2, -2, 1, 5, 6], [4, 3, -3]),
    (3, 4): ([-1, 2, 1, -2, 3, 4], [3, 4, -3]),
    (3, 6): ([-1, 2, 1, -2, 4, 5, 3, 4], [6, 3, -3]),
    (3, 8): ([-1, 2, 1, -2, 4, 3, 7, 3, 4, 8], [5, 6, -3]),
    (5, 6): ([-1, 2, 1, -2, 3, 6, 5, 4], [5, 6, -3]),
    (5, 8): ([-1, 2, 1, -2, 3, 6, 5, 4, 7, 6], [5, 8, -3]),
    (5, 10): ([-1, 2, 1, -2, 3, 6, 5, 8, 5, 4, 7, 10], [9, 6, -3]),
}

LONG = {
    (0, 7): ([-2, -3, 1, 2, 7], [-1]),
    (0, 8): ([-3, 1, -2, 2, 3, 8], [-1]),
    (0, 9): ([-2, 1, -3, 2, 3, 4, 9], [-1]),
    (0, 10): ([-2, 1, -3, 3, 2, 5, 4, 10], [-1]),
    (0, 11): ([-2, 1, -3, 3, 4, 2, 6, 5, 11], [-1]),
    (1, 7): ([-3, 1, 2, -2, 2, 3, 7], [-1, 1]),
    (1, 8): ([-3, 1, -2, 2, 1, 8], [-1, 2]),
    (1, 9): ([-3, 1, 2, -2, 3, 4, 2, 5, 9], [-1, 1]),
    (1, 10): ([-2, 1, 1, -3, 2, 3, 4, 10], [-1, 2]),
    (1, 12): ([-2, 1, 1, 2, -3, 3, 4, 5, 6, 12], [-1, 2]),
    (3, 9): ([-3, 2, 3, 1, -2, 4, 4, 5, 9], [3, -1]),
    (3, 10): ([-2, -3, 3, 3, 2, 1, 4, 10], [-1, 4]),
    (3, 11): ([-3, 1, 4, -2, 3, 4, 5, 2, 6, 7, 11], [3, -1]),
    (3, 12): ([-1, -2, 4, 3, -3, 3, 4, 5, 6, 12], [1, 2]),
    (3, 14): ([-2, -3, 3, 2, 5, 4, 3, 1, 6, 7, 8, 14], [-1, 4]),
    (5, 11): ([-1, -3, 4, 2, 5, -2, 5, 6, 6, 7, 11], [1, 3]),
    (5, 12): ([-2, -1, 4, 5, -3, 1, 5, 6, 6, 12], [3, 2]),
    (5, 13): ([-1, -2, -3, 6, 5, 5, 2, 6, 7, 4, 8, 9, 13], [1, 3]),
    (5, 14): ([-1, 2, -2, 3, 6, -3, 5, 5, 6, 7, 8, 14], [4, 1]),
    (5, 16): ([-1, -2, 4, -3, 6, 5, 5, 6, 1, 7, 8, 9, 10, 16], [2, 3]),
}


def base(values):
    result = Counter({-3: 1, -2: 1, -1: 1})
    result.update(dict(enumerate(values, 1)))
    return result


def fits(q, H, L, D):
    """All demands below q exact. Above, use at most the extra requests."""
    r = D.copy()
    r.subtract(H+L)
    stop = max(D)+int(r[max(D)] > 0)
    return (all(v >= 0 for v in r.values())
            and set(+r) == set(range(q, stop)))


def longer(u, y):
    g = 4 if not u else 3 if y % 2 else 5
    p = g+1
    start = next(x for i, x in LONG if i == u and x <= y and (y-x) % p == 0
                 and (not u or x % 2 == y % 2))
    H, L = LONG[u, start]
    H = H[:]
    for i in range(start, y, p):
        H.extend(range(i-g, i))
        H.append(i+p)
    return y-g, H, L


def audit():
    for q, H, L in SHORT:
        w = len(H)-len(L)
        assert q in (w, w-1)
        check((H, L), w, Counter(H+L))

    def short(V, first):
        D = base(V)
        assert any(q <= first and fits(q, H, L, D)
                   and max(H+L) <= len(V)
                   and all(D[i] > H.count(i)+L.count(i)
                           for i in range(q, len(V)+1))
                   for q, H, L in SHORT), V

    for i in range(1, 7):
        short([1]*(i-1)+[3], i)
    for u in (1, 3, 5):
        pre = [1]*(u-1)
        short(pre+[2, 4], u+1)
        short(pre+[2, 2, 2, 2], u)
        for k in range(4):
            short(pre+[2, 2]+[1]*k+[2 if k == 2 else 3], u+2+k)
    for (u, t), (H, L) in WHOLE.items():
        D = base([1]*t)
        if u:
            D.update([u, u+1])
        check((H, L), len(H)-len(L), D)
    for u in (0, 1, 3, 5):
        for y in range(7 if not u else u+6, 40):
            q, H, L = longer(u, y)
            D = base([1]*(q-1))
            if u:
                D.update([u, u+1])
            D[y] += 1
            check((H, L), q+1, D)
            assert len(H) == q+(3 if u else 2)


def three(values):
    D = base(values)
    t = len(values)
    for q, H, L in SHORT:
        if fits(q, H, L, D) and (max(H+L) < t or D[t] > 1):
            return finish((q, H, L, []), D)
    for u in (0, 1, 3, 5):
        if (u, t) in WHOLE:
            H, L = WHOLE[u, t]
            if Counter(H+L) == D:
                return H, L
        v = u+2 if u else 1
        y = next((i for i in range(v, t+1) if D[i] > 1), t)
        if y >= (u+6 if u else 7):
            q, H, L = longer(u, y)
            if fits(q, H, L, D):
                return finish((q, H, L, []), D)
    raise AssertionError(values)


def middle(C):
    k = C.index(0)
    assert k and all(v >= 2 and v % 2 == 0 for v in C[:k])
    values = C[k+1:]
    t = len(values)
    assert all(v > 0 for v in values) and parity(C)
    if not t:
        return terminal(C[:k])
    if k % 2 == 0:
        r = k % 4 or 4
        out = assign(C[:k-r]) if k > r else ([], [])
        for c in C[k-r:k]:
            n = c//2
            append(out, [0]*n, [0]*(n-1))
        D = Counter(range(-r, 0))
        D.update(dict(enumerate(values, 1)))
        if r == 2:
            row = (1, [-2, 1], [-1], [])
        elif values[3] >= 2:
            row = (1+int(values[0] == 1), [-4, -3, 1, 4], [-1, -2], [])
        else:
            row = (1, [-4, -3, 2, 3], [-1, -2], [])
        append(out, *finish(row, D))
    elif k % 4 == 1:
        out = assign(C[:k-1]) if k > 1 else ([], [])
        n = C[k-1]//2
        append(out, [0]*n, [0]*(n-1))
        if t % 2 == 0:
            D = [1]+[values[i ^ 1] for i in range(t)]
            h, l = terminal(D)
            unflip = lambda j: j+2*(j % 2)-1
            append(out, [unflip(j) for j in h], [unflip(j) for j in l])
        else:
            while values[1] == 1:
                assert values[0] % 2 and len(values) >= 4
                append(out, [-1, 2], [])
                pairs = (values[0]-1)//2
                append(out, [-1]*pairs, [-1]*pairs)
                values = values[2:]
            assert values[1] >= 2
            D = Counter({-1: 1, **dict(enumerate(values, 1))})
            append(out, *finish((1, [-1, 2], [], []), D))
    else:
        out = assign(C[:k-3]) if k > 3 else ([], [])
        for c in C[k-3:k]:
            n = c//2
            append(out, [0]*n, [0]*(n-1))
        append(out, *three(values))
    return out


def verify(C):
    H, L = middle(C)
    assert Counter(H+L) == Counter(dict(enumerate(C)))
    N = sum(C)
    labels = [i//2 if i % 2 == 0 else N-1-i//2 for i in columns(H, L)]
    assert sorted(labels) == list(range(N))
    lo = len(C)+1
    hi = lo+N-1
    P = [hi-j//2 if j % 2 == 0 else -lo+(j+1)//2 for j in range(len(C))]
    assert sorted(abs(P[j]-x) for j, x in zip(H+L, labels)) == list(range(lo, hi+1))


def main():
    audit()
    tested = 0
    for a in (1, 3, 5, 7):
        for parts in product(([1, 1], [2, 2], [3, 1], [2, 4]), repeat=3):
            V = sum(parts, [])
            verify([2, 4]*((a-1)//2)+[6, 0]+V)
            tested += 1
            if V[0] % 2 == 0:
                verify([2]*a+[0]+V+[2])
                tested += 1
    for u in (0, 1, 3, 5):
        for t in range(u+1 if u else 2, 32, 2):
            suffix = [1]*t
            if u:
                suffix[u-1:u+1] = [2, 2]
            verify([2, 4, 6, 0]+suffix)
            suffix[-1] += 2
            verify([2, 4, 6, 0]+suffix)
            tested += 2
    print(f"Checked every seed row and {tested} terminal placements.")


if __name__ == "__main__":
    main()
