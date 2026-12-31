# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Local checks for separating the two ends when 1 and 2 are missing.

Verify the elementary transfer on four contracted vertices. Enumerate
possible sets for the center together with the distinguished singleton,
using a necessary condition on the paths between contact labels. Finally
test transfer times of the first four labels at each end.
"""

import argparse
from collections import Counter
from itertools import product


def connected(edges, n):
    part = {0}
    for _ in range(n):
        for x, y in edges:
            if x in part or y in part:
                part.update((x, y))
    return len(part) == n


def transfer():
    # Vertices are the singleton, the growing end, and the two parts
    # of the center. Both parts have both contacts with the growing end.
    a, b, s, t = range(4)
    st, bt = (s, t), (b, t)
    options = [(s,), (t,), (s, t)]
    for one, two in product(options, repeat=2):
        joins = [
            [(b, s), bt] + [(a, x) for x in xs]
            for xs in (one, two)
        ]
        trees = {
            p for p in product(*joins, [st, bt]) if connected(p, 4)
        }
        sources = [(a, x) for x in one]
        targets = [(a, x) for x in two]
        for e, f in product(sources, targets):
            for link in (st, bt):
                assert (e, (b, s), link) in trees
                assert ((b, s), f, link) in trees
        queue = [(sources[0], (b, s), st)]
        reached = set(queue)
        for p in queue:
            for q in trees - reached:
                if sum(i != j for i, j in zip(p, q)) == 1:
                    reached.add(q)
                    queue.append(q)
        if ((b, s), targets[0], st) not in reached:
            assert one == two and len(one) == 1


def center(n, x, a, mask, counts):
    # Bits in mask mark the center or a. Supplied hypotheses include
    # at least one even label of the original end, now outside the mask.
    R = mask ^ (1 << a)
    if R & (R >> 1) & ((1 << x) - 1):
        return
    if all(mask >> i & 1 for i in range(2, x + 1, 2)):
        return
    counts["sets"] += 1
    B = (2 << n) - 1 - mask
    anchors = R & (B << 1 | B >> 1) & (B << 2 | B >> 2)
    # Every edge of a tree joining all anchors must miss ALL
    # center-to-end pairs at its length.
    possible = [
        h for h in range(3, n + 1)
        if R & R >> h and not R & (B >> h | B << h)
    ]
    assert all(h >= a + 2 for h in possible)
    if anchors.bit_count() >= 2:
        counts["multiple"] += 1
        forced = {}
        for i in range(n + 1):
            if not anchors >> i & 1:
                continue
            inc = [h for h in possible if (R >> h | R << h) >> i & 1]
            if not inc:
                return
            if len(inc) == 1:
                h = inc[0]
                if h in forced and i - forced[h] != h:
                    counts["repeat"] += 1
                    return
                forced[h] = i
        raise AssertionError((n, x, a, mask, possible))
    labels = [i for i in range(n + 1) if mask >> i & 1]
    assert all(j - i <= 2 for i, j in zip(labels, labels[1:]))
    assert labels[0] >= 3 and labels[-1] == n - 1
    assert n - 3 in labels
    assert anchors == 1 << labels[0]
    counts["remaining"] += 1


def center_cases(limit):
    counts = Counter()
    # Larger x only forbids more consecutive pairs. Use the actual
    # x to keep the even-label condition in the right range.
    for n in range(11, limit + 1):
        for x in range((n + 1) // 2 + 3, n - 4):
            for a in range(x + 3, n - 1):
                base = 31 << (a - 2)
                # No consecutive members through x and x itself absent.
                def low(start, used):
                    yield used
                    for j in range(start, x):
                        yield from low(j + 2, used | 1 << j)

                outside = [i for i in range(x + 1, n) if not base >> i & 1]
                for hi in product([False, True], repeat=len(outside)):
                    high = sum(1 << i for i, bit in zip(outside, hi) if bit)
                    for extremes in (0, 1 | 1 << n):
                        if base & 1 << n and not extremes:
                            continue
                        for small in low(2, 0):
                            center(n, x, a, base | extremes | high | small,
                                   counts)
    return counts


def timings():
    # L_i is a time for label i. H_i is a time counted from the right.
    # Time 0 is always in the end. Time 4 is never in it, and can
    # include the distinguished singleton by relaxing the restrictions.
    # At most three distinct intermediate times need to be ordered.
    tried = 0
    for tau, left, right in product(range(1, 4), range(4), range(5)):
        L, H = [tau, 0, left, 0], [tau, 4, right, 4]
        count = 0
        for i in range(1, 4):
            pairs = [(L[j], H[i - j]) for j in range(i + 1)]
            old = {min(p) for p in pairs} - {0}
            new = {max(p) for p in pairs} - {4}
            valid = old & new
            if not valid:
                break
            if valid == {tau} and (tau, tau) not in pairs:
                count += 1
        else:
            assert count >= 2
            tried += 1
    return tried


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=25)
    args = parser.parse_args()
    transfer()
    print("contact patterns", 9)
    print("timings requiring multiple changes", timings())
    print("center sets", dict(center_cases(args.max_n)))


if __name__ == "__main__":
    main()
