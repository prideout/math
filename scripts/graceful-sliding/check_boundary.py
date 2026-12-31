# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Test the boundary restriction on binary words, without using a prefix.

Use *all* pairs of period lengths. If every initial slot can reach a
later slot, test that deleting the claimed edges isolates the initial
slots from one another and from those later slots. This is stronger
than checking any one set of paths. Label 0 gets a separate test.
"""

import argparse
from collections import Counter


def fill(neighbors, start):
    reached = 1 << start
    pending = reached
    while pending:
        bit = pending & -pending
        pending ^= bit
        extra = neighbors[bit.bit_length() - 1] & ~reached
        pending |= extra
        reached |= extra
    return reached


def test(n, word, a, length, periods, counts):
    p = periods[0]
    assert p > length
    # Build the graph without contracting the interval. The diagonal
    # arguments of the proof are not needed for the checks.
    pairs = [(x, x + h) for h in periods for x in range(n + 1 - h)]
    graph = [0] * (n + 1)
    for x, y in pairs:
        graph[x] |= 1 << y
        graph[y] |= 1 << x
    slots = ((1 << length) - 1) << (a + 1)
    tail = slots
    for j in range(1, (length - 1) // 2 + 1):
        tail ^= 1 << (a + j)
        if not all(fill(graph, a + i) & tail for i in range(1, j + 1)):
            break
        counts[j] += 1
        cut = [0] * (n + 1)
        for x, y in pairs:
            if x < j and y - x > n + 1 - p:
                continue
            cut[x] |= 1 << y
            cut[y] |= 1 << x
        for i in range(1, j + 1):
            assert fill(cut, a + i) & slots == 1 << (a + i)

        if j == 1:
            assert not word & 1
            # Remove 0 entirely and test the possible neighbors of 0.
            cut = [adj & ~1 for adj in graph]
            first = fill(cut, a + 1)
            assert first & tail == 0
            left = [d for d in periods if first >> d & 1]
            right = [d for d in periods if fill(cut, d) & tail]
            assert left and right
            for h in left:
                for k in right:
                    assert (word >> (h - 1) ^ word >> (k - 1)) & 1
                    assert h + k > n + 1


def check(n):
    counts = Counter()
    for word in range(1, 1 << (n + 1)):
        # Cheap prefilter for an occurrence of 1000 in label order.
        ones = word & ~(word >> 1 | word >> 2 | word >> 3)
        ones &= (1 << ((n - 2) // 2 + 1)) - 1
        if not ones:
            continue
        periods = [h for h in range(4, n + 1)
                   if not (word ^ (word >> h)) & ((1 << (n + 1 - h)) - 1)]
        if len(periods) < 2:
            continue
        while ones:
            bit = ones & -ones
            ones ^= bit
            a = bit.bit_length() - 1
            for length in range(3, min(n - a, n + 1 - 2 * a) + 1):
                b = n - a - length
                if word >> (a + length) & 1 or periods[0] > max(a, b):
                    break
                counts[0] += 1
                test(n, word, a, length, periods, counts)
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=18)
    total = Counter()
    for n in range(4, parser.parse_args().max_n + 1):
        total.update(check(n))
        print(n, sorted(total.items()), flush=True)
