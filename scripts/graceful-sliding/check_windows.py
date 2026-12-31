# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Enumerate prefixes whose trees all meet a fixed interval.

A prefix is the byte string of lower endpoints, in increasing length.
No short completion or restriction on its positions is used here.
"""

import argparse
from collections import Counter

from check_small import is_forest


def prefixes(n, m, window):
    # Lengths above m on the labels 0,...,n. Once two window labels
    # have merged, later contractions cannot separate them.
    def visit(d, word):
        if len(set(word[window])) < m + 1:
            return
        if d == m:
            yield b""
            return
        for p, (x, y) in enumerate(zip(word, word[d:])):
            if x != y:
                child = word.replace(bytes([y]), bytes([x]))
                for tail in visit(d - 1, child):
                    yield tail + bytes([p])

    yield from visit(n, bytes(range(n + 1)))


def classify(n, m, window):
    # With one position omitted, every set of completions is a clique.
    trees = list(prefixes(n, m, window))
    parent = list(range(len(trees)))

    def root(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for offset in range(n - m - 1):
        seen = {}
        for i, tree in enumerate(trees):
            key = tree[:offset] + tree[offset + 1:]
            j = seen.setdefault(key, i)
            parent[root(i)] = root(j)
    return {t: root(i) for i, t in enumerate(trees)}


def check_example():
    fixed = classify(11, 1, slice(0, 3))
    assert sorted(Counter(fixed.values()).values()) == [6, 72836]
    small = {
        bytes([p, 7, 3, q, 5, 0, 0, 0, 1, 0])
        for p, q in [(2, 1), (2, 6), (4, 1), (4, 4), (4, 6), (6, 4)]
    }
    start = bytes([2, 7, 3, 1, 5, 0, 0, 0, 1, 0])
    assert {t for t in fixed if fixed[t] == fixed[start]} == small

    middle = bytes([2, 7, 0]) + start[3:]
    finish = bytes([1]) + middle[1:]
    assert middle not in fixed and fixed[finish] != fixed[start]
    for t in (start, middle, finish):
        assert is_forest(12, [(p, p + d) for d, p in enumerate(b"\2" + t, 1)])
    assert len(set(classify(11, 1, slice(0, 4)).values())) == 1
    print("12 vertices, lengths 2 to 11: 6 + 72836 prefixes, exit verified")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=0,
                        help="also test all minimal windows through this order")
    args = parser.parse_args()
    check_example()
    for n in range(2, args.through):
        for m in range(1, n):
            # Window size m+2. Reflection covers the other starts.
            for a in range((n - m - 1) // 2 + 1):
                results = classify(n, m, slice(a, a + m + 2))
                sizes = sorted(Counter(results.values()).values())
                if len(sizes) != 1:
                    print(f"{n=}, {m=}, {a=}, {sizes=}")
        print(f"Checked all windows on {n + 1} vertices", flush=True)


if __name__ == "__main__":
    main()
