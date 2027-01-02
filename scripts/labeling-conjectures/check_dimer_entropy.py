#!/usr/bin/env -S uv run --no-project
"""Exact small checks for workbook/graceful-entropy.md."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import gcd, prod

from check_dimers import assignments


def heights(n, offsets, weighted):
    z = Counter()
    for p, v, _ in assignments(n, offsets):
        if weighted == 0:
            weight = 1
        else:
            # In the second case allow holes in the edge set.
            weight = prod((2*i*j+5*i+3*j+1) % 7+(weighted == 1)
                          for i, j in enumerate(p))
        if weight:
            z[v] += weight
    return z


def verify(z, n):
    checks = triangles = 0
    for k in (2, 3, 4):
        for group in combinations_with_replacement(z, k):
            if len(set(group)) == 1:
                continue
            v = tuple(sum(column)//k for column in zip(*group))
            if sum(v) != n:
                continue
            assert z[v]**k >= prod(z[y] for y in group)
            checks += 1
            if k == 3 and len(v) == 4:
                a, b, c = group
                triangles += ((a[1]-b[1])*(a[2]-c[2]) !=
                              (a[2]-b[2])*(a[1]-c[1]))
    return checks, triangles


def main():
    assert heights(5, (-3, 0, 1, 2), 0) == {
        (1, 1, 3, 0): 2, (2, 0, 0, 3): 1, (0, 5, 0, 0): 1,
        (1, 2, 1, 1): 4}
    checks = triangles = 0
    for n in range(3, 10):
        for height in (3, 4):
            for d in combinations(range(1-n, n), height):
                if d[0] >= 0 or d[-1] <= 0:
                    continue
                if height == 4 and (d[3]-d[0] < n or
                                    gcd(*(u-d[0] for u in d)) != 1):
                    continue
                for weighted in (0, 1, 2):
                    z = heights(n, d, weighted)
                    assert len(z) <= n+2
                    count, noncollinear = verify(z, n)
                    checks += count
                    triangles += noncollinear
    assert triangles > 0
    print(f"{checks} inequalities, {triangles} noncollinear triples passed.")


if __name__ == "__main__":
    main()
