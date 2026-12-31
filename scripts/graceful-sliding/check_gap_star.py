# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Verify the star argument on sets X with unequal gaps.

Contract the outside of the branch to one vertex. Edge 0 represents the
unit attachment, which can be made at any member of X. We may scale all
offsets by a common integer greater than one, so the internal lengths
are longer than the attachment. The coupling to the rest of the tree
is otherwise arbitrary.
"""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations


def candidates(labels):
    """Nonstars with translation equivalence and the initial list fixed."""
    points = set(labels)
    r = labels[1]
    j = 1
    while j + 1 < len(labels) and labels[j + 1] == (j + 1) * r:
        j += 1
    if j == len(labels) - 1:
        return

    options = {}
    rank = {x: i for i, x in enumerate(labels)}
    for d in labels[1:]:
        choices = [0]
        if d > labels[j]:
            for p in range(1, labels[-1] - d + 1):
                if (p in points) != (p + d in points):
                    break
                if p in points:
                    assert rank[p + d] - rank[p] == rank[d]
                    choices.append(p)
        options[d] = choices
    if all(len(v) == 1 for v in options.values()):
        return

    def extend(i, components, tree):
        if i == 0:
            if any(tree.values()):
                yield tree
            return
        d = labels[i]
        for p in options[d]:
            a, b = components[rank[p]], components[rank[p + d]]
            if a != b:
                child = components.replace(bytes([a]), bytes([b]))
                yield from extend(i - 1, child, tree | {d: p})

    yield from extend(len(labels) - 1, bytes(range(len(labels))), {0: 0})


def valid(tree):
    """Test the new tree directly on the original offsets and outside."""
    components = {v: v for v in tree} | {-1: -1}
    for d, p in tree.items():
        u = p if p in tree else -1
        v = p + d if d and p + d in tree else -1
        a, b = components[u], components[v]
        if a == b:
            return False
        for x in components:
            if components[x] == b:
                components[x] = a
    return True


def moves(labels, tree, stats):
    f = min(d for d, p in tree.items() if p)
    m = min(p for p in tree.values() if p)
    if m < f:
        for d, x in tree.items():
            for t in (0, m):
                if t >= x:
                    continue
                assert t + d in tree
                for a in labels:
                    if a + m not in tree:
                        continue
                    step = tree | {m: a}
                    if valid(step) and valid(step | {d: t}):
                        stats["two slides"] += 1
                        return [(m, a), (d, t)]
        raise AssertionError("no branch move")

    r = labels[1]
    end = r
    chain = []
    while end in tree and end < f:
        chain.append((end, r))
        end += r
    if end == f:
        stats["chain"] += 1
        for d, x in tree.items():
            if x != f:
                continue
            assert r + d in tree
            if valid(tree | {d: r}):
                return [(d, r)]
            if valid(tree | dict(chain) | {d: r}):
                return [*chain, (d, r)]
        raise AssertionError("no chain move")

    assert end not in tree and r + f in tree and end <= 2 * f
    stats["outside"] += 1
    for x in labels:
        if 0 < x < end and x % r == 0:
            continue
        step = tree | dict(chain) | {0: x}
        if valid(step) and valid(step | {f: r}):
            return [*chain, (0, x), (f, r)]
    raise AssertionError("no attachment")


def run(n):
    stats = Counter()
    for size in range(1, n):
        for middle in combinations(range(1, n), size):
            labels = (0, *middle, n)
            for tree in candidates(labels):
                assert valid(tree)
                steps = moves(labels, tree, stats)
                current = tree.copy()
                for d, p in steps:
                    current[d] = p
                    assert valid(current)
                assert all(d < steps[-1][0] for d, _ in steps[:-1])
                d = steps[-1][0]
                assert current[d] < tree[d]
    print(f"span={n} nonstars={sum(stats.values())}", dict(stats), flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-span", type=int, default=14)
    for span in range(2, parser.parse_args().max_span + 1):
        run(span)
