#!/usr/bin/env -S uv run --no-project
"""Mixed pairs and unmarked groups of type C. See graceful-mixed-pairs.md."""

from collections import Counter
from itertools import product

from check_early_leaves import categories, label
from check_middle_gap import middle
from check_mixed_centers import finish
from check_penultimate import tree
from check_slot_residues import append, assign
from check_unmarked import active, marked, promote, size


def forward(out, v):
    assert v > 0 and v % 2
    append(out, [0]*(v//2+1), [0]*(v//2))


def gap(C, skip, x, mode):
    out = [], []
    for v in C[:skip]:
        forward(out, v)
    C = C[skip:]
    if mode == 'first':
        if C[0] % 2:
            forward(out, C[0])
            C = C[1:]
        append(out, *middle(C))
        return out
    r = x % 4
    if x > r:
        append(out, *assign(C[:x-r]))
    C = C[x-r:]
    for v in C[:r]:
        forward(out, v-1)
    D = Counter(range(-r, 0))
    D.update(dict(enumerate(C[r:])))
    if mode == 'even':
        assert C[r] % 2 and C[r+1] == 0
        if r == 1:
            row = (2, [-1, 0, 4], [], [(0, 0, 0)])
        else:
            row = (2, [-2, -3, 3, 2], [-1, 0], [(0, 0, 0)])
    else:
        assert r == 3 and C[r] == 0
        row = (1, [-1, -2, 2], [2, -3], [])
    append(out, *finish(row, D))
    return out


def build(groups):
    if ans := label(groups):
        return ans
    A, C, B, D = categories(groups)
    b = len(B)
    assert b and all(sorted(v % 2 for v in active(groups, i)) == [0, 1]
                     for i in B)
    for i in B:
        if groups[i].count(0) >= 3 and 1 in groups[i]:
            return tree(groups, i)[0]
    assert all(not marked(groups, i) for i in C)
    lead = [i for i in A if marked(groups, i)]
    U = [i for i in A if i not in lead]
    x = sum(size(groups[i]) for i in U+C)
    X = min(B, key=lambda i: groups[i].count(0))
    rest = [i for i in B if i != X]
    values = [active(groups, i) for i in range(len(groups))]
    for i in B:
        values[i].sort(key=lambda v: v % 2)
    assert x % 2 and b % 4 in (2, x % 4)

    def choose(order, i, j, mode='first'):
        skip = sum(size(groups[z]) for z in lead)
        return promote(groups, order, i, j,
                       lambda counts: gap(counts, skip, x, mode), values)

    if groups[X].count(0) == 1:
        if x == b == 1:
            if C:
                return choose([lead, [], [X]+C, D], C[0], 0)
            if lead:
                # Put the marked A group after the unmarked singleton.
                U += lead
                lead = []
            else:
                assert D
                j = D[0]
                if groups[j].count(0) == 1:
                    return choose([U+[j], [], B, D[1:]], j, 0)
                return choose([U, [j], B, D[1:]], j, 0)
        order = [lead+[X]+U, C, rest, D]
        if x % 4 == 3:
            return choose(order, X, 1)
        values[X].reverse()
        return choose(order, X, 2)

    order = [lead+U, C+[X], rest, D]
    if b % 2 == 0:
        values[X].reverse()
        return choose(order, X, 1, 'even')
    if x % 4 == 3:
        return choose(order, X, 0, 'three')
    return choose(order, X, 1)


def main():
    count = 0
    for x, b in product((1, 3, 5, 7), range(1, 9)):
        for z, early, extra in product((1, 3), (1, 3), (1, 5)):
            for first in ([], [[1]], [[1, 3, 1]]):
                for ending in ([], [0, 0]):
                    A = first+[[2]*x+ending]
                    B = [[z, 4]+[0]*early for _ in range(b)]
                    G = A+B+[[0]*extra for _ in range((b+len(first)) % 2)]
                    if label(G) is None:
                        build(G)
                        count += 1
    print(f"Checked {count} trees with mixed pairs missed by the two passes.")


if __name__ == "__main__":
    main()
