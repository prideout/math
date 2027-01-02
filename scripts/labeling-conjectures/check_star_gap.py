#!/usr/bin/env -S uv run --no-project
"""Small direct checks for workbook/graceful-stars.md."""

from itertools import combinations

from check_gaps import check_insert


def subsets(labels):
    labels = sorted(labels)
    for n in range(len(labels) + 1):
        for part in combinations(labels, n):
            yield set(part)


def direct(k, B, D):
    """All (center, number of children) pairs, by listing new edges."""
    m = max([k - 1, *D])
    U = set(range(k, k + B))
    old = [d if d in D else d + B for d in range(1, m + 1)]
    for r in U:
        for children in subsets(U - {r}):
            lengths = old + list(U - children) + [abs(r - x) for x in children]
            if children and sorted(lengths) == list(range(1, m + B + 1)):
                yield r, len(children)


def forced(k, B, D):
    """Apply the three steps, yielding all positive child counts."""
    if any(d >= k for d in D):
        return
    C = set(range(1, k)) - D
    L = {x for x in C if x < B}
    if C != {x for x in range(1, k) if x % B in L}:
        return
    U = set(range(k, k + B))
    W = {k + (x - k) % B for x in L}
    for r in U - W:
        used, ends = set(), set()
        for x in W:
            while x >= k and x not in used and x != r:
                used.add(x)
                x = abs(r - x)
            ends.add(x)
        if ends != L:
            continue
        v = max(0, r - 2*k + 1)
        for b in range(0, v + 1, 1 if v % 2 else 2):
            if used or b:
                yield r, len(used) + b


def long_block(k, B, D):
    """Predict every position with B > kq when C is nonempty."""
    C = set(range(1, k)) - D
    for j in (0, min(C) + max(C)):
        if j >= k or (j and {j - c for c in C} != C):
            continue
        q0 = k + len(D) - j
        for q in range(q0, (B - 1) // k + 1):
            if (q - q0) % 2 == 0 or (B - q - len(C)) % 2 == 0:
                yield B + j, B - q


def small_cases():
    for k in range(1, 8):
        for B in range(2, 8):
            for D in subsets(range(1, k + 1)):
                pairs = set(forced(k, B, D))
                assert pairs == set(direct(k, B, D))
                u = len(D)
                star = D == set(range(B, (u + 1)*B, B))
                star &= k in (u*B + 1, (u + 1)*B)
                assert star == any(t == B - 1 for _, t in pairs)


def check_bound():
    for k in range(2, 9):
        for D in subsets(range(1, k)):
            for B in (k + 1, 3*k, 3*k + 1, 8*k + 5):
                pairs = set(forced(k, B, D))
                if len(D) == k - 1:
                    assert {B - t for _, t in pairs} == set(range(k, B))
                else:
                    predicted = set(long_block(k, B, D))
                    assert {(r, t) for r, t in pairs if k*(B-t) < B} == predicted
                if not D and B == 3*k:
                    assert (k, B - 3) in pairs


def one_miss(k):
    """Use the reflected example, then insert at its new parent."""
    m = 2*k - 2
    edges = [(m, m - d) for d in range(1, m + 1) if d != k - 1]
    edges.append((m - k + 1, 0))
    z, g = m - k, m
    edges = [(x + k*(x >= g), y + k*(y >= g)) for x, y in edges]
    r = z + 2*k - 1
    edges.extend([(z, g), (z, r)])
    edges.extend((r, x) for x in range(g + 1, r))
    assert check_insert(edges, r, g) == k


if __name__ == "__main__":
    small_cases()
    print("Forced choices and the no-sibling test agree with direct assignment")
    check_bound()
    for k in range(3, 16):
        one_miss(k)
    print("Large blocks, equality and the one-missed-edge gap checked")
