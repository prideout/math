# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check the one-sided leaf theorem, including its local version.

The ambient interval starts at 0 and leaves at least d extra
labels on the right. We always treat a d-contact outside the
rooted tree as an exit. On every other edge, only translations
to the right by at most d are tested.
"""

import argparse
from collections import Counter
from itertools import combinations

from check_translates import trees
from check_translation_balance import cut


def test(t, labels, root, i, count):
    edge = t[i]
    d = edge[1] - edge[0]
    upper = max(labels) + d
    fixed = t[:i] + t[i + 1:]
    inner = cut(t, root, edge)
    part = labels - inner
    moves = []
    for y in part:
        for x in (y - d, y + d):
            if x < 0 or x > upper or x in part:
                continue
            if x not in labels:
                count["exit"] += 1
                return
            moves.append(tuple(sorted((x, y))))
    assert edge in moves
    old = False
    for e in moves:
        for a, b in fixed:
            side = cut(fixed + (e,), root, (a, b))
            new = labels - side
            for s in range(1, d + 1):
                # Both translated endpoints fit. A move is useful
                # if one lies in the detached part, even on an exit.
                if (a + s in new) != (b + s in new):
                    if e == edge:
                        count["direct"] += 1
                        return
                    old = True
                    break
    if old:
        count["reposition"] += 1
        return
    count["stuck"] += 1
    assert part == {edge[0]} and edge[0] < d
    assert moves == [edge]


def check(n, size, count):
    for positions in combinations(range(n + 1), size):
        labels = set(positions)
        for tree in trees(size):
            t = tuple(tuple(sorted((positions[a], positions[b])))
                      for a, b in tree)
            if len({b - a for a, b in t}) != size - 1:
                continue
            for root in positions:
                for i in range(len(t)):
                    test(t, labels, root, i, count)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-label", type=int, default=7)
    parser.add_argument("--size", type=int, default=6)
    args = parser.parse_args()
    total = Counter()
    for k in range(2, args.size + 1):
        check(args.max_label, k, total)
    print(sum(total.values()), dict(total))
