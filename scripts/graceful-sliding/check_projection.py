# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Compare longest-edge common completions with blocks of the short-edge graph.

A word records a forest partition, using the least label of each component
as its symbol. Parallel edges have the same completions and block, so only
their unordered pairs of symbols matter.
"""

import argparse
from functools import lru_cache


def joins(word, length):
    return {
        (min(x, y), max(x, y))
        for x, y in zip(word, word[length:])
        if x != y
    }


def merge(word, x, y):
    return word.replace(bytes([y]), bytes([x]))


def extend(word, length):
    for x, y in joins(word, length):
        yield merge(word, x, y)


@lru_cache(maxsize=100_000)
def cuts(word, length):
    """Every two-component partition obtained by adding lengths down to 1."""
    if length == 0:
        return frozenset([word])
    return frozenset(
        cut
        for child in extend(word, length)
        for cut in cuts(child, length - 1)
    )


def projection(word, m, edges):
    parts = {edge: edge for edge in edges}
    used = set()
    for cut in cuts(word, m - 1):
        crossing = {e for e in edges if cut[e[0]] != cut[e[1]]}
        if not crossing:
            continue
        used.update(crossing)
        joined = {parts[e] for e in crossing}
        if len(joined) > 1:
            new = min(joined)
            for e in edges:
                if parts[e] in joined:
                    parts[e] = new
        if len(set(parts.values())) == 1:
            break
    assert used == edges
    return parts


def components(vertices, edges, omit=None):
    parts = {v: v for v in vertices if v != omit}
    for x, y in edges:
        if omit in (x, y):
            continue
        left, right = parts[x], parts[y]
        if left != right:
            for v in parts:
                if parts[v] == right:
                    parts[v] = left
    return parts


def blocks(word, m, edges):
    # Two edges are in the same block iff no vertex separates them.
    vertices = set(word)
    graph = edges.union(*(joins(word, d) for d in range(1, m)))
    signature = {e: [] for e in edges}
    for v in vertices:
        parts = components(vertices, graph, v)
        for x, y in edges:
            signature[x, y].append(parts[y if x == v else x])
    return signature


def partition(classes):
    groups = {}
    for edge, name in classes.items():
        groups.setdefault(tuple(name), set()).add(edge)
    return {frozenset(group) for group in groups.values()}


def check(n):
    words = {bytes(range(n))}
    total = split = largest = 0
    for m in reversed(range(1, n - 1)):
        words = {child for word in words for child in extend(word, m + 1)}
        total += len(words)
        for word in words:
            edges = joins(word, m)
            assert edges
            actual = partition(projection(word, m, edges))
            expected = partition(blocks(word, m, edges))
            assert actual == expected, (word, m, actual, expected)
            if len(actual) > 1:
                assert len(set(components(set(word), edges).values())) == 1
                assert n - 1 >= 2 * m + 2
                largest = max(largest, m)
                split += 1
    cuts.cache_clear()
    return total, split, largest


def skipped_example(k):
    """Lower endpoints for every fixed length, leaving 1,...,k-2,k."""
    if k == 7:
        # A small example on 43 labels with the same two marked residues.
        return dict(zip([6, *range(8, 43)], [
            13, 5, 1, 4, 0, 3, 7, 8, 13, 1, 4, 0, 3, 0, 1, 12, 1, 9,
            0, 0, 0, 1, 6, 1, 4, 0, 0, 0, 1, 5, 1, 4, 0, 0, 0, 0,
        ], strict=True))

    h = k - 2
    fixed = {d: 0 for d in range(k - 1, h * k + 8) if d != k}
    for j in range(1, h + 1):
        fixed[j * k + 2] = 1
    for j in range(2, h + 1):
        fixed[j * k] = 1 if j != 2 else k + 1
    fixed[2 * k - 2] = fixed[3 * k - 2] = 3

    fixed[2 * k + 4] = k
    for j in range(1, h):
        fixed[j * k + 3] = k - 3
    fixed[h * k + 3] = 4
    fixed[h * k + 1] = 5
    fixed[3 * k + 1] = k - 1
    fixed[3 * k + 3] = k + 2
    fixed[k + 1] = 2 * k - 2
    fixed[2 * k + 1] = 3 * k - 2
    fixed[4 * k + 1] = 2 * k + 4
    for j in range(5, h):
        fixed[j * k + 1] = j + 1
    return fixed


def check_skip(k):
    fixed = skipped_example(k)
    n = max(fixed)
    assert sorted(fixed) == [k - 1, *range(k + 1, n + 1)]
    parent = list(range(n + 1))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for d, i in fixed.items():
        assert 0 <= i <= n - d
        a, b = sorted((find(i), find(i + d)))
        assert a != b
        parent[b] = a
    for i in range(n + 1):
        if i % k == 2 and i != k + 2:
            assert find(i) == i
        else:
            assert find(i) == int(i % k in (1, 3))
    if k <= 11:
        word = bytes(map(find, range(n + 1)))
        edges = joins(word, k)
        assert len(partition(blocks(word, k - 1, edges))) == 1
        assert partition(projection(word, k - 1, edges)) == {
            frozenset([(0, 2)]), frozenset(edges - {(0, 2)})
        }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-vertices", type=int, default=12)
    parser.add_argument("--skip", type=int, metavar="K",
                        help="check skipped-length examples through K")
    args = parser.parse_args()
    if args.skip is not None:
        check_skip(7)
        for k in range(10, args.skip + 1):
            check_skip(k)
        print(f"Checked k = 7 and 10 through {args.skip}.")
        return
    print("vertices  prefix partitions  disconnected projections  largest m")
    for n in range(3, args.max_vertices + 1):
        print(n, *check(n), sep="\t", flush=True)


if __name__ == "__main__":
    main()
