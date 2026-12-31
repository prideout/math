# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check the rank bound after identifying the extremes and deleting a label."""

import argparse
from functools import cache


def check(n, b):
    # In the word 0 represents both extremes and b is never merged.
    init = bytes(range(n))
    edges = [
        [(i, (i + d) % n) for i in range(n + 1 - d) if b not in (i, i + d)]
        for d in range(n)
    ]

    @cache
    def add(word, d):
        for i, j in edges[d]:
            x, y = word[i], word[j]
            if x != y:
                word = word.replace(bytes([max(x, y)]), bytes([min(x, y)]))
        return word

    @cache
    def count(word, d, k):
        rank = n - len(set(word))
        assert rank >= min(2 * k - 1, n - 2), (n, b, word, k)
        if rank == n - 2 or d == 0:
            return 1 << d
        return count(word, d - 1, k) + count(add(word, d), d - 1, k + 1)

    if n >= 5:
        for d in range(1, n):
            rank = n - len(set(add(init, d)))
            assert (rank < 2) == (b == 1 and d == n - 1), (n, b, d)
    total = count(init, n - 1, 0)
    assert total == 1 << (n - 1)
    add.cache_clear()
    count.cache_clear()
    return total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-vertices", type=int, default=18)
    args = parser.parse_args()
    for n in range(3, args.max_vertices):
        # Reflection of all labels preserves lengths.
        total = sum(check(n, b) for b in range(1, n // 2 + 1))
        print(n + 1, total, flush=True)


if __name__ == "__main__":
    main()
