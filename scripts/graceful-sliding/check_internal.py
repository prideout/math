# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check the first steps of making staircase edges internal.

Use labels 1,...,m with root 0. Each exterior position reduces to an
edge (0,x). Parallel choices are interchangeable in a single slide.
"""

import argparse
from itertools import product


def positions(m, left, right, k):
    for d in range(1, m + 1):
        edges = [(x, x + d) for x in range(1, m + 1 - d)]
        if d >= k:
            for x in range(1, m + 1):
                if 1 - left <= x - d <= 0 or m < x + d <= m + right:
                    edges.append((0, x))
        yield edges


def merge(word, x, y):
    if word[x] != word[y]:
        return word.replace(bytes([word[y]]), bytes([word[x]]))
    return None


def candidates(m, k, edges):
    """Generate exactly the trees with no immediate slide of k inside."""
    for mask in range(1, (1 << k) - 1):
        b = [False] + [bool(mask & (1 << (x % k))) for x in range(1, m + 1)]
        choices = []
        for d, pairs in enumerate(edges, 1):
            if d == k:
                choices.append([(x, y) for x, y in pairs if not x and b[y]])
            else:
                choices.append([(x, y) for x, y in pairs if b[x] == b[y]])

        def visit(d, word):
            if d == 0:
                yield ()
                return
            for x, y in choices[d - 1]:
                child = merge(word, x, y)
                if child is not None:
                    for tree in visit(d - 1, child):
                        yield (*tree, (x, y))

        yield from visit(m, bytes(range(m + 1)))


def slides(tree, choices):
    for i, pairs in enumerate(choices):
        word = bytes(range(len(tree) + 1))
        for j, (x, y) in enumerate(tree):
            if i != j:
                word = merge(word, x, y)
                assert word is not None
        for x, y in pairs:
            if (x, y) != tree[i] and word[x] != word[y]:
                yield (*tree[:i], (x, y), *tree[i + 1:])


def check(m, k, left, right):
    choices = list(positions(m, left, right, k))
    blocked = set(candidates(m, k, choices))
    count = len(blocked)
    # Every tree outside the set is already successful or can slide
    # length k inside. Delete any tree with a slide to such a tree.
    while blocked:
        old = len(blocked)
        for tree in list(blocked):
            if any(other not in blocked for other in slides(tree, choices)):
                blocked.remove(tree)
        if old == len(blocked):
            raise AssertionError((m, k, left, right, next(iter(blocked))))
    return count


def examples():
    for left, right, k, p, variants, escape in [
        (1, 2, 3, (3, 1, 0, 2), {3: [0, 3]}, [(1, 4), (3, 1)]),
        (1, 2, 9, (11, 1, 4, 2, 3, 3, 4, 3, 5, 0, 0, 2),
         {3: [4, 7], 4: [2, 6], 11: [0, 3]}, [(8, 0), (5, 1), (12, 1)]),
    ]:
        m = len(p)
        labels = [0] * left + list(range(1, m + 1)) + [0] * right

        def convert(t):
            return tuple(tuple(sorted((labels[x], labels[x + d])))
                         for d, x in enumerate(t, 1))

        choices = list(positions(m, left, right, k))
        component = {convert(t) for t in product(*(
            variants.get(i, [x]) for i, x in enumerate(p, 1)
        ))}
        # The four-label example has two parallel positions for length 3.
        assert len(component) == (1 if m == 4 else 8)
        reached = {convert(p)}
        queue = list(reached)
        for tree in queue:
            assert all(e in pairs for e, pairs in zip(tree, choices))
            assert tree[k - 1][0] == 0
            if m == 12:
                assert tree[-1][1] not in (1, m)
            for other in slides(tree, choices):
                if other not in reached:
                    reached.add(other)
                    queue.append(other)
        assert component == reached

        choices = list(positions(m, left, right, 1))
        for d, x in escape:
            new = (*p[:d - 1], x, *p[d:])
            assert convert(new) in slides(convert(p), choices)
            p = new


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--length", type=int, choices=range(2, 11))
    parser.add_argument("--max-free", type=int)
    args = parser.parse_args()
    examples()
    for k in ([args.length] if args.length else [3, 4, 5]):
        maximum = args.max_free or 2 * k - 1
        for m in range(max(5, k + 1), maximum + 1):
            count = sum(check(m, k, left, right)
                        for left in range(1, m + 1)
                        for right in range(left, m + 1))
            print(f"m={m}, k={k}, initially blocked={count}", flush=True)


if __name__ == "__main__":
    main()
