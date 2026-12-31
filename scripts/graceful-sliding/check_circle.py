# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Verify the arithmetic in the ordinary roots test independently.

Try every widely separated pair of full residue classes, also allowing
one singleton. We only test the mixed equation, without requiring a word
or a prefix. At each coefficient there are at most two unknowns besides
the background, one per block covering this position. Comparing with
the predicted form also tests whether the two-label case can occur.
"""

import argparse
from collections import Counter
from itertools import combinations


def choices(n, m):
    for x in range(1, n):
        yield (x,)
    for p in range(m + 1, n):
        for x in range(1, min(p, n - p)):
            if (n - x) % p:
                yield tuple(range(x, n, p))


def solve(n, m, a, b):
    labels = sorted(a + b)
    # Compute [m] F_A F_B using first differences.
    diff = [0] * n
    level = 0
    for x in a:
        for y in b:
            j = (x + y - 2) % n
            diff[j] += 1
            diff[(j + m) % n] -= 1
            level += j + m >= n

    def residuals():
        height = level
        for change in diff:
            height += change
            yield height

    phi = list(residuals())
    t = m - 2
    background = phi[labels[0] - 1 + t]
    # All gaps other than the seam see the background only.
    for x, y in zip(labels, labels[1:]):
        if any(z != background for z in phi[x - 1 + t:y - 1]):
            return None

    rows = [[] for _ in range(n)]
    for block, sites in enumerate((b, a)):
        for x in sites:
            for j in range(t):
                rows[(x - 1 + j) % n].append(block * t + j)

    free = [None] * (2 * t)
    todo = list(zip(rows, phi))
    while todo:
        left = []
        for row, value in todo:
            value -= background
            variables = []
            for i in row:
                if free[i] is None:
                    variables.append(i)
                else:
                    value -= free[i]
            if len(variables) == 0:
                if value:
                    return None
            elif len(variables) == 1:
                free[variables[0]] = value
            else:
                left.append((row, value + background))
        assert len(left) < len(todo)
        todo = left
    assert None not in free
    return background, free[:t], free[t:]


def check_form(n, m, a, b, background, pa, pb):
    if n + a[0] - a[-1] <= m - 2:
        a, b, pa, pb = b, a, pb, pa
    assert background == 1 and len(b) == 2
    gamma, delta = b[0], n - b[1]
    d = gamma + delta
    assert d <= m - 2
    assert all(y - x == m + d for x, y in zip(a, a[1:]))
    s, r = a[-1] - (n - d - m), d + m - a[0]
    assert 1 <= s < gamma and 1 <= r < delta
    k, rem = divmod(m + d - s - r, 2 * d)
    assert not rem and k >= 1
    expected = [0] * (m - 2)
    for j in range(k):
        for i in range(d):
            expected[s - 1 + 2 * d * j + i] = -1
    assert pa == expected
    assert pb == [int(gamma - 1 <= j < m - delta - 1)
                  for j in range(m - 2)]
    return len(a), k


def check(bound):
    total = 0
    forms = Counter()
    for n in range(2, bound + 1):
        for m in range(4, (n - 4) // 2 + 1):
            for a, b in combinations(choices(n, m), 2):
                if len(a) + len(b) < 3:
                    continue
                if any(abs(x - y) <= m for x in a for y in b):
                    continue
                values = solve(n, m, a, b)
                total += 1
                if values:
                    forms[check_form(n, m, a, b, *values)] += 1
        if n % 10 == 0 or n == bound:
            print(n, total, sum(forms.values()), dict(forms), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bound", type=int, nargs="?", default=44)
    args = parser.parse_args()
    check(args.bound)
