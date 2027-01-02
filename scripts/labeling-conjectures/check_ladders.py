#!/usr/bin/env -S uv run --no-project
"""Check the three-parent criterion in workbook/graceful-ladders.md.

U, D are normalized. The choices from i are A: i, B: i+h, C: E-i.
For restrictions, give forbidden pairs (i, color), colors 0, 1, 2.
"""

from collections import Counter, defaultdict
from itertools import combinations, product

A, B, C = range(3)


def strips(U, D, h, E, forbidden=()):
    """Return forced counts and strips, or None on forced failure.

    A strip records its first horizontal color, and for each column
    the possible colors of the rung. Empty rungs are allowed.
    """
    assert h > 0 and len(U) == len(D)
    paths = defaultdict(dict)
    for white, sites in enumerate((U, D)):
        for x in sites:
            i, r = divmod(x, h)
            t, s = divmod(E-r, h)
            j = 2*i+1-white
            row = int(r > s or (r == s and j > t))
            if row:
                j = 2*t+1-j
            paths[min(r, s)][j, row] = (x, white)

    forced = [0, 0]
    result = []
    for r, sites in paths.items():
        t, s = divmod(E-r, h)
        cols = sorted({j for j, _ in sites})

        def allowed(u, v, color):
            if u not in sites or v not in sites:
                return False
            x, white = sites[u]
            y, other = sites[v]
            assert white != other
            if white:
                x, y = y, x
            assert (x, x+h, E-x)[color] == y
            return (x, color) not in forbidden

        # Cut imbalance fixes every single horizontal crossing.
        imbalance = 0
        used = set()
        for j in cols:
            for row in (0, 1):
                if (j, row) in sites:
                    imbalance += 1-2*sites[j, row][1]
            if not imbalance:
                continue
            if abs(imbalance) != 1:
                return None
            row = (j % 2 == 0) ^ (imbalance < 0)
            u, v = (j, int(row)), (j+1, int(row))
            if u in used or v in used or not allowed(u, v, j % 2):
                return None
            used.update((u, v))
            forced[j % 2] += 1

        prev = None
        for j in cols:
            u, v = (j, 0), (j, 1)
            assert (u in sites and u not in used) == (
                v in sites and v not in used)
            if u not in sites or u in used:
                continue
            if prev != j-1 or not all(
                allowed((j-1, row), (j, row), (j-1) % 2) for row in (0, 1)
            ):
                rungs = []
                result.append((j % 2, rungs))
            colors = [C] if allowed(u, v, C) else []
            if r == s and j == t and allowed(u, v, t % 2):
                colors.append(t % 2)
            rungs.append(colors)
            prev = j
    return forced, result


def possible(data, a, b):
    """Use the sorted even strips. All ordinary rungs must be available."""
    if data is None:
        return False
    forced, chunks = data
    rest = [a-forced[A], b-forced[B]]
    costs = [[], []]
    capacity = 0
    for first, rungs in chunks:
        assert all(C in choices for choices in rungs)
        size = len(rungs)
        if len(rungs[-1]) == 2:
            alt = rungs[-1][1]
            if rest[alt] % 2:
                rest[alt] -= 1
                size -= 1
        capacity += size//2
        if size and size % 2 == 0:
            costs[first].append(size//2)
    if any(x < 0 or x % 2 for x in rest):
        return False
    need = [x//2 for x in rest]
    slack = capacity-sum(need)
    if slack < 0:
        return False
    for x, group in zip(need, costs):
        take = max(0, len(group)-slack)
        if sum(sorted(group)[:take]) > x:
            return False
    return True


def shifted(p, c, d):
    return Counter({(a+d*(c == A), b+d*(c == B)): z
                    for (a, b), z in p.items()})


def polynomial(data):
    """Return all coefficients in A, B. The C exponent is redundant."""
    if data is None:
        return Counter()
    forced, chunks = data
    p = Counter({tuple(forced): 1})
    for first, strip in chunks:
        prev = Counter()
        for i, colors in enumerate(strip):
            q = shifted(prev, (first+i-1) % 2, 2)
            for color in colors:
                q.update(shifted(p, color, 1))
            prev, p = p, q
    return p


def direct(U, D, h, E, forbidden=()):
    choices = Counter()

    def visit(i, unused, a, b):
        if i == len(U):
            choices[a, b] += 1
            return
        x = U[i]
        for j, y in enumerate((x, x+h, E-x)):
            if y in unused and (x, j) not in forbidden:
                visit(i+1, unused-{y}, a+(j == A), b+(j == B))
    visit(0, set(D), 0, 0)
    return choices


def test(U, D, h, E, forbidden=()):
    data = strips(U, D, h, E, forbidden)
    got = polynomial(data)
    want = direct(U, D, h, E, forbidden)
    assert got == want, (U, D, h, E, forbidden, data, got, want)
    if all(color != C for _, color in forbidden):
        n = len(U)
        for a in range(n+1):
            for b in range(n-a+1):
                assert possible(data, a, b) == ((a, b) in want)


if __name__ == "__main__":
    example = strips(range(12), range(1, 13), 3, 12)
    assert not possible(example, 7, 4) and possible(example, 9, 2)
    sequence = [(i-1, i+2, 11-i)["ABC".index(letter)]
                for i, letter in enumerate("BAACAAAAABAA")]
    assert sorted(sequence) == list(range(12))
    count = 0
    for n in range(1, 6):
        sets = list(combinations(range(5), n))
        for U, D, h, E in product(sets, sets, range(1, 5), range(9)):
            test(U, D, h, E)
            count += 1

    # Interval choices with an extra forbidden edge of each kind.
    for n in range(2, 8):
        for h, d, e in product(range(1, 5), range(-2, 3), range(-2, 3)):
            for forbidden in ((), ((n//2, A),), ((1, B), (0, C))):
                test(range(n), range(d, n+d), h, n-1+e, forbidden)
                count += 1
    print(f"{count} ladder tests passed.")
