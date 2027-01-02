#!/usr/bin/env -S uv run --no-project
"""Construct and check the assignments in graceful-slot-polynomials.md."""

from collections import Counter
from itertools import permutations, product


def columns(high, low):
    """The child slot of each high row, then each low row."""
    return ([2*y-j for y, j in enumerate(high)] +
            [2*t+1+j for t, j in enumerate(low)])


def check(block, width, counts):
    high, low = block
    assert len(high)-len(low) == width
    assert Counter(high+low) == counts, (high, low, counts)
    n = len(high)+len(low)
    assert sorted(columns(high, low)) == list(range(n)), (high, low)
    return block


def append(out, high, low):
    a, b = out
    cursor = len(a)-len(b)
    a.extend(cursor+j for j in high)
    b.extend(cursor+j for j in low)


def repeat(block, j, h, t, n):
    """Insert n extra pairs. Verify the two suffixes at the original cut."""
    high, low = block
    z = columns(high, low)
    p, q = 2*h-j, 2*t+j+1
    assert 0 <= min(p, q) and max(p, q) <= len(z)+1
    moved = z[h:len(high)] + z[len(high)+t:]
    assert set(moved) == (set(range(p, len(z), 2)) |
                          set(range(q, len(z), 2)))
    high[h:h] = [j]*n
    low[t:t] = [j]*n


# Rows for m = 4 or 6 and a step of 4, or m = 2 and a step of 2.
SEEDS = {
    (0, 2): [-2, 2, 1, 2],
    (1, 2): [0, -2, 3, 3],
    (2, 4): [0, -4, 3, 1, 6, 6, 5],
    (2, 6): [0, -6, 3, 1, 4, 8, 5, 8, 7],
    (3, 4): [0, -4, 2, 1, 7, 7, 5],
    (3, 6): [0, -6, 2, 1, 7, 4, 9, 5, 9],
}
LOOPS = [[2, 1], [3, 2], [3, 4, 1, 6], [1, 4, 7, 2]]


def long_row(s, m):
    """Increase m without repeating any search or copying long suffixes."""
    loop = LOOPS[s]
    step = len(loop)
    b = 2 if step == 2 else 4 + m % 4
    assert b <= m and m % 2 == 0
    high = ([0] if s else []) + [-m]
    tail = SEEDS[s, b][len(high):]
    for start in range(0, m-b, step):
        high.extend(j+start for j in loop)
    high.extend(j+m-b for j in tail)
    return high, [s]


def short_row(s, m, x=0, y=0):
    """Special rows and pairs at offsets in the table."""
    if m == 2 and s == 3:
        row = [0, -3, 3, 4, 4], [2]
        repeat(row, 3, 5, 1, x)
    elif m == 2 and s == 1:
        row = [-3, 2, 2], [0]
    elif m == 2:
        assert s == 0
        row = long_row(s, m)
        repeat(row, 1, 2, 1, x)
    elif m == 4 and s == 0:
        row = long_row(s, m)
        repeat(row, 3, 4, 1, y)
        repeat(row, 2, 4, 1, x)
    elif m == 4 and s == 1:
        row = long_row(s, m)
        repeat(row, 2, 5, 1, x)
    elif m == 4 and s == 2:
        row = [-4, 0, 3, 6, 1, 5, 6], [2]
        repeat(row, 2, 4, 0, x)
    elif m == 4 and s == 3 and x:
        row = [-4, 2, 2, 3, 2, 1, 7, 7], [0, 5]
        repeat(row, 2, 4, 1, x-1)
    else:
        row = long_row(s, m)
    return row


def step(s, m, x=0, y=0):
    """Return the cursor offset q, the terminal offset e, and the row.

    The initial debt is at 0, the next at 2m. x and y are extra pairs
    after the cut. Verify each request vector against the sweep rule.
    """
    q, e = m, 1+(s >= 2)
    if m == 2 and s:
        q, e = 3, s
    w = 2*m+e-q
    counts = Counter(range(w))
    counts[-q] += 1
    if s:
        counts[2*m-q] -= 1
        counts[2*m+s-q] += 2
    else:
        counts[2*m-q] += 1
    if m == 2:
        counts[6-q if s else 3-q] += 2*x
    elif m == 4:
        counts[6-q] += 2*x
        counts[7-q] += 2*y
    row = short_row(s, m, x, y)
    return q, e, check(row, w, counts)


def single_interval(counts):
    """Even ends at 0 and D. Each interior multiple of four occurs once."""
    D = len(counts)-1
    assert D > 0 and D % 4 == 0
    assert all(c == 1 for c in counts[4:D:4])
    r = [(c-1)//2 for c in counts]
    out = [], []
    a = cursor = 0
    while True:
        # Look for the first usable pair. Leave the last four positions
        # to the finish at distance eight if the first option fails.
        b = a+4
        s = 0
        if b < D:
            if r[b+1]:
                s = 1
            elif b+4 < D and r[b+3]:
                s = 3
            else:
                b += 4
                while b < D:
                    s = next((i for i in (1, 2, 3) if r[b+i]), 0)
                    if s:
                        break
                    b += 4
        m = (b-a)//2
        x = y = 0
        if m == 2:
            if not s:
                x = r[a+3]
            elif s == 3:
                x = r[a+6]
        if m == 4:
            x = r[a+6]
            if not s:
                y = r[a+7]
        q, e, row = step(s, m, x, y)
        assert cursor <= a+q
        for i in range(cursor, a+q):
            append(out, [0]*(r[i]+1), [0]*r[i])
        append(out, [0]*r[a+q], [0]*r[a+q])
        append(out, *row)
        if not s:
            append(out, [-1]*r[D], [-1]*r[D])
            break
        r[b+s] -= 1
        assert r[b+s] >= 0 and e <= s
        a, cursor = b, b+e
    return check(out, D+1, Counter(dict(enumerate(counts))))


def assign(counts):
    """Positive counts, with two even entries in the same residue mod 4."""
    assert min(counts) >= 1
    left, right = [i for i, c in enumerate(counts) if c % 2 == 0]
    assert (right-left) % 4 == 0
    out = [], []
    for n in counts[:left]:
        append(out, [0]*(n//2+1), [0]*(n//2))
    a = left
    for b in range(a+4, right+1, 4):
        if b != right and counts[b] == 1:
            continue
        segment = list(counts[a:b+1])
        if a != left:
            segment[0] -= 1
        if b != right:
            segment[-1] = 2
        high, low = single_interval(segment)
        if b != right:
            assert high.pop() == b-a
        append(out, high, low)
        a = b
    for n in counts[right+1:]:
        append(out, [0]*(n//2+1), [0]*(n//2))
    return check(out, len(counts), Counter(dict(enumerate(counts))))

def tree(counts):
    """Place one leaf at every grandchild, keeping the branch order."""
    m, n = len(counts), sum(counts)
    assert m % 2 == 1
    M = m + 2*n
    parents = [M-i//2 if i % 2 == 0 else 1+i//2 for i in range(m)]
    edges = [(0, j) for j in parents]
    high, low = assign(counts)
    k, r = len(high), len(low)
    a, b = m//2+1, M-m//2-1
    children = [a+i//2 if i % 2 == 0 else b-i//2 for i in range(n)]
    for i, (j, z) in enumerate(zip(high+low, columns(high, low), strict=True)):
        u, v = parents[j], children[z]
        assert abs(u-v) == (b-i if i < k else a+i-k)
        edges.append((u, v))
    a, b = a+(n+1)//2, b-n//2
    for i, u in enumerate(children):
        edges.append((u, a+i//2 if i % 2 else b-i//2))
    assert sorted(v for u, v in edges) == list(range(1, M+1))
    assert sorted(abs(u-v) for u, v in edges) == list(range(1, M+1))
    return edges


def check_seeds():
    """Check the induction on m by subtracting the two prefix multisets."""
    for (s, m), high in SEEDS.items():
        loop = LOOPS[s]
        p = len(loop)
        cut = 1 + (s > 0)
        assert high[cut-1] == -m
        row = long_row(s, m)
        assert row == (high, [s])
        w = m+1+(s >= 2)
        counts = Counter(range(w))
        counts[-m] += 1
        counts[m] -= 1
        counts[m+s] += 2
        check(row, w, counts)
        # The negative parent and its child move with the endpoints.
        prefix = high[:cut-1] + [s]
        child = [0, s+1] if s else [1]
        for fixed, added in [(prefix, loop),
                             (child, [2*y-j for y, j in enumerate(loop, cut)])]:
            assert Counter(fixed+added) == Counter(
                list(range(p)) + [p+j for j in fixed])
    for s in (0, 1, 3):
        step(s, 2)
    for s in (0, 1, 2, 3):
        step(s, 4)
        step(s, 4, 1, int(s == 0))


def cancellation():
    """The two terms of the smallest vanishing signed coefficient."""
    c = [2, 1, 1, 1, 2]
    terms = []
    for z in permutations(range(7)):
        js = [2*i-u for i, u in enumerate(z[:-1])] + [z[-1]-1]
        if sorted(js) == [j for j, q in enumerate(c) for _ in range(q)]:
            assert js[-1] == 2
            inv = sum(a > b for i, a in enumerate(z) for b in z[i+1:])
            terms.append((-1)**inv)
    assert sorted(terms) == [-1, 1]


def main():
    check_seeds()
    cancellation()
    cases = 0
    for d in (1, 2, 3, 4, 5, 9, 14):
        D = 4*d
        # A single extra pair in each position and jointly in two blocks.
        for j in range(D+1):
            c = [2] + [1]*(D-1) + [2]
            c[j] += 4
            tree(c)
            cases += 1
        for first, last in product(range(8), repeat=2):
            c = [4] + [1]*(D-1) + [6]
            for i in range(3):
                c[1+i] += 2*((first >> i) & 1)
                c[D-1-i] += 6*((last >> i) & 1)
            tree([3, *c, 5])
            cases += 1
    for c in ([2, 9, 5, 7, 3, 9, 7, 5, 2],
              [2, 3, 1, 3, 1, 1, 5, 9, 1, 3, 1, 7, 2],
              [2]+[3, 9, 7, 1]*6+[1, 7, 9, 2]):
        tree(c)
        cases += 1
    print("Slot rows, insertion identities and cancellation checked.")
    print(f"Verified {cases} graceful labelings.")


if __name__ == "__main__":
    main()
