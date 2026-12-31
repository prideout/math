# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Complete prescribed edges to a graceful tree close to the star at 0.

Here n is the largest label. Use --edges for one instance, with endpoints
given in pairs. With no arguments run rank tests and verify the sharp family.
"""

import argparse
import random
from collections import Counter
from itertools import combinations

from check_small import is_forest


def parts(edges):
    """Nontrivial components of a forest, indexed by their members."""
    blocks = {}
    for u, v in edges:
        a = blocks.setdefault(u, {u})
        b = blocks.setdefault(v, {v})
        if a is b or u == v:
            raise ValueError("A cycle among the required edges")
        if len(a) < len(b):
            a, b = b, a
        for w in b:
            blocks[w] = a
        a.update(b)
    return blocks


def reserve(n, prescribed, counts):
    """Indices whose spokes may be omitted, including prescribed colors."""
    t = len(prescribed)
    if t < 1 or n < 12 * t:
        raise ValueError("Expected at least one edge and n >= 12t")
    colors = {v - u for u, v in prescribed}
    if len(colors) != t or any(not 0 <= u < v <= n or v - u == n
                               for u, v in prescribed):
        raise ValueError("Expected different lengths between 1 and n-1")
    blocks = parts([(0, n), *prescribed])
    children = set(blocks) - {0, n}
    for v, group in blocks.items():
        if 0 not in group and v == min(group):
            root = min(group, key=lambda x: (min(x, n - x), -x))
            children.remove(root)
    low = [i for i in range(1, 2 * t + 1) if i not in colors][:t]

    def choose():
        base = colors | children | set(low)
        high = {n - j for j in range(1, t)}
        for j in range(t - 1, 0, -1):
            if sum(min(i, n - i) <= j for i in children) > j:
                counts["tail"] += 1
                return base | high
            high.remove(n - j)
        return base

    h = choose()
    if len(h) == 3 * t and not any(u in children for u, v in prescribed):
        # Every smaller endpoint is a root. Change just one root.
        assert n - 1 not in children and 0 not in colors
        u = prescribed[0][0]
        assert 0 not in blocks[u]
        children.add(u)
        children.remove(max(blocks[u]))
        assert sum(i <= t for i in children) <= 1
        counts["reroot"] += 1
        h = choose()
    if len(h) == 3 * t:
        assert any(u in children for u, v in prescribed)
        assert not (children & (colors | set(low)))
        h.remove(low[-1])
        counts["drop"] += 1
    assert len(h) <= 3 * t - 1
    return h


def contract(n, prescribed, h):
    local = [(u if u in h else 0, v if v in h else 0) for u, v in prescribed]
    blocks = parts(local)
    symbols = {i: min(blocks.get(i, {i})) for i in h}
    colors = h - {v - u for u, v in prescribed}
    assert len(set(symbols.values()) | {0}) == len(colors) + 1
    choices = {}
    for d in sorted(colors, reverse=True):
        positions = h | {i - d for i in h} | {0}
        pairs = {}
        for p in sorted(positions):
            if 0 <= p <= n - d:
                x, y = symbols.get(p, 0), symbols.get(p + d, 0)
                if x != y:
                    pairs.setdefault((min(x, y), max(x, y)), p)
        choices[d] = pairs
    return choices


def dependencies(selected, source, target):
    """Colors on the unique path, or None for an independent addition."""
    stack = [(source, ())]
    seen = {source}
    while stack:
        u, path = stack.pop()
        if u == target:
            return path
        for d, (a, b) in selected.items():
            if u == a or u == b:
                v = b if u == a else a
                if v not in seen:
                    stack.append((v, (*path, d)))
                    seen.add(v)
    return None


def augment(selected, choices, first):
    queue = [first]
    previous = {first: None}
    for d in queue:
        for pair in choices[d]:
            path = dependencies(selected, *pair)
            if path is None:
                while True:
                    selected[d] = pair
                    if d == first:
                        return True
                    d, pair = previous[d]
            for e in path:
                if e not in previous:
                    previous[e] = d, pair
                    queue.append(e)
    return False


def solve(n, prescribed, h):
    choices = contract(n, prescribed, h)
    answer = {v - u: u for u, v in prescribed}
    selected = {}
    for d in choices:
        if not augment(selected, choices, d):
            return None
    for d, pair in selected.items():
        answer[d] = choices[d][pair]
    positions = tuple(answer.get(d, 0) for d in range(1, n + 1))
    actual = [(p, p + d) for d, p in enumerate(positions, 1)]
    assert set(prescribed) <= set(actual)
    assert is_forest(n + 1, actual)
    assert sum(p != 0 for p in positions) <= 3 * len(prescribed) - 1
    return positions


def feasible(n, prescribed, h):
    """Check every Rado inequality after fixing spokes outside h."""
    choices = contract(n, prescribed, h)
    for k in range(1, len(choices) + 1):
        for subset in combinations(choices, k):
            forest = {}
            for d in subset:
                for p in choices[d]:
                    if dependencies(forest, *p) is None:
                        forest[len(forest)] = p
                        if len(forest) == k:
                            break
                if len(forest) == k:
                    break
            if len(forest) < k:
                return False
    return True


def top_test(n, prescribed):
    colors = {v - u for u, v in prescribed}
    missing = [d for d in range(n - 1, n - len(prescribed), -1)
               if d not in colors]

    def search(edges, index):
        if index == len(missing):
            return True
        d = missing[index]
        for i in range(n - d + 1):
            trial = [*edges, (i, i + d)]
            if is_forest(n + 1, trial) and search(trial, index + 1):
                return True
        return False

    return search([(0, n), *prescribed], 0)


def check(n, prescribed, counts):
    if not is_forest(n + 1, [(0, n), *prescribed]):
        return
    h = reserve(n, prescribed, counts)
    possible = top_test(n, prescribed)
    assert feasible(n, prescribed, h) == possible, (n, prescribed, h)
    assert (solve(n, prescribed, h) is not None) == possible
    counts["checked"] += 1
    counts["infeasible"] += not possible


def test(samples):
    counts = Counter()
    for t in range(1, 3):
        n = 12 * t
        edges = list(combinations(range(n + 1), 2))
        edges.remove((0, n))
        for prescribed in combinations(edges, t):
            if len({v - u for u, v in prescribed}) == t:
                check(n, prescribed, counts)
    rng = random.Random(137)
    for t in (3, 4, 5):
        for _ in range(samples):
            n = rng.randrange(12 * t, 18 * t + 1)
            pool = list(range(n + 1))
            if rng.randrange(2):
                pool = [i for i in pool if min(i, n - i) <= t + 2]
            prescribed = {}
            while len(prescribed) < t:
                a, b = sorted(rng.sample(pool, 2))
                if b - a < n:
                    prescribed[b - a] = a, b
            check(n, list(prescribed.values()), counts)
    print(dict(counts), flush=True)
    for t in range(1, 65):
        n = 12 * t
        prescribed = [(3 * t, v) for v in range(n - t, n)]
        h = reserve(n, prescribed, counts)
        result = solve(n, prescribed, h)
        assert result and sum(p != 0 for p in result) == 3 * t - 1
    print("Verified the sharp family through t = 64")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--edges", type=int, nargs="+")
    parser.add_argument("--n", type=int)
    parser.add_argument("--samples", type=int, default=500)
    args = parser.parse_args()
    if not args.edges:
        test(args.samples)
        return
    if args.n is None or len(args.edges) % 2:
        parser.error("Supply --n and a list of endpoint pairs")
    pairs = zip(args.edges[::2], args.edges[1::2])
    prescribed = [tuple(sorted(edge)) for edge in pairs]
    try:
        h = reserve(args.n, prescribed, Counter())
    except ValueError as exc:
        parser.error(str(exc))
    result = solve(args.n, prescribed, h)
    if result is None:
        print("No graceful completion")
    else:
        print(result)
        print("Edges missing 0", sum(p != 0 for p in result))


if __name__ == "__main__":
    main()
