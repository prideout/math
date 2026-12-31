# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check the reduction of disjoint transpositions for every label size.

See workbook/graceful-sliding/near-stars.md. A form stores the values of a label
on all generators of the current cone. Elements 2i and 2i+1 of labels
are the endpoints a_i < b_i. Statements about the support are needed
only for parameters where all these labels are distinct.
"""

import argparse
from collections import Counter
from functools import lru_cache
from itertools import product

from check_four import Subdivide, add, graph, orient, sign, split, subtract


def patterns(k):
    """Solve b_i = a_i + g_i with every gap in another pair."""
    choices = [[j for j in range(2 * k) if j // 2 != i] for i in range(k)]
    for gaps in product(*choices):
        labels = [None] * (2 * k)
        for i in range(k):
            labels[2 * i] = tuple(int(t <= i) for t in range(k))
        for _ in range(k):
            changed = False
            for i, j in enumerate(gaps):
                if labels[2 * i + 1] is None and labels[j] is not None:
                    labels[2 * i + 1] = add(labels[2 * i], labels[j])
                    changed = True
            if not changed:
                break
        # Unresolved dependencies would give a cycle of strict increases.
        if None not in labels:
            yield tuple(labels)


def locate(x, labels):
    """Find x, prove absence, or request a split."""
    if x in labels:
        return labels.index(x)
    for y in labels:
        sign(subtract(x, y))
    return None


def deletion(labels):
    """A token path b -> a staying in the support at or below b."""
    adj = []
    for i, x in enumerate(labels):
        y = labels[i ^ 1]
        adj.append([labels.index(t) for t in (add(x, y), subtract(x, y))
                    if t in labels])
    for b in range(1, len(labels), 2):
        todo = [b]
        seen = {b}
        for i in todo:
            if i == b - 1:
                return True
            for j in adj[i]:
                if j not in seen:
                    seen.add(j)
                    if all(x <= y for x, y in zip(labels[j], labels[b])):
                        todo.append(j)
    return False


def trace(labels, z):
    """Follow x -> z - sigma(x) up to 0. Abort if an image is negative."""
    path = []
    x = z
    while True:
        assert x not in path
        path.append(x)
        token = labels[labels.index(x) ^ 1] if x in labels else x
        if token == z:
            return tuple(path)
        x = subtract(z, token)
        if sign(x) < 0:
            return None
        locate(x, labels)


def active_labels(labels, path):
    return labels + tuple(x for x in path if x not in labels)


def ordered(labels, path):
    """No vertex has an earlier path vertex among its strict ancestors."""
    active = active_labels(labels, path)
    for i, x in enumerate(path):
        while x in labels:
            x = add(x, labels[labels.index(x) ^ 1])
            if locate(x, active) is None:
                break
            if x in path[:i]:
                return False
    return True


@lru_cache(maxsize=32768)
def route(edges, start, target):
    """Return the least overhead found, or -1 if we need more joins."""
    seen = {}
    order = sorted(range(len(start)), key=lambda i: start[i] == target[i])

    def search(tree, budget):
        if tree == target:
            return True
        if budget <= seen.get(tree, -1):
            return False
        seen[tree] = budget
        _, cuts = orient(tree)
        for i in order:
            if tree[i] == target[i]:
                continue
            x, y = target[i]
            if ((cuts[i] >> x) ^ (cuts[i] >> y)) & 1:
                if search(tree[:i] + (target[i],) + tree[i + 1:], budget):
                    return True
        if not budget:
            return False
        for i in order:
            cost = 2 if tree[i] == target[i] else 1
            if cost > budget:
                continue
            for x, y in edges[i]:
                if (x, y) in (tree[i], target[i]):
                    continue
                if ((cuts[i] >> x) ^ (cuts[i] >> y)) & 1:
                    other = tree[:i] + ((x, y),) + tree[i + 1:]
                    if search(other, budget - cost):
                        return True
        return False

    for extra in range(5):
        if search(start, extra):
            return extra
    return -1


def detour(labels, path):
    """Both prescribed positions of each edge are known to exist."""
    z = path[0]
    active = active_labels(labels, path)
    start = []
    target = []
    for i, x in enumerate(active):
        if x in labels:
            parent = add(x, labels[i ^ 1])
            j = locate(parent, active)
            pair = (1 + (i ^ 1), 0 if j is None else 1 + j)
        else:
            pair = (0, i + 1)
        start.append(tuple(sorted(pair)))
        if x in path:
            j = 0 if x == z else 1 + active.index(subtract(z, x))
            pair = (1 + active.index(z), j)
        target.append(tuple(sorted(pair)))

    # Any original pair sum is a lower bound on N. Use one of them
    # to justify extra positions. All active labels exist independently.
    sums = (add(a, b) for a, b in zip(labels[::2], labels[1::2]))
    edges, ambiguous = graph(max(sums, key=sum), active)
    extra = route(edges, tuple(start), tuple(target))
    if extra < 0 and ambiguous:
        raise Subdivide(ambiguous.most_common(1)[0][0])
    return extra


def classify(labels):
    if len(set(labels)) < len(labels):
        return "duplicate"
    if deletion(labels):
        return "deletion"

    # Before subdividing, look for a different test that already works.
    pending = []
    for a, b in zip(labels[::2], labels[1::2]):
        g = subtract(b, a)
        t = labels[labels.index(g) ^ 1]
        try:
            if sign(subtract(t, a)) < 0 and locate(add(t, g), labels) is None:
                return "vacancy"
        except Subdivide as error:
            pending.append(error.args[0])

    paths = []
    for z in sorted(labels[1::2], key=sum, reverse=True):
        try:
            path = trace(labels, z)
            if path:
                if ordered(labels, path):
                    return "ordered"
                paths.append(path)
        except Subdivide as error:
            pending.append(error.args[0])

    if paths:
        try:
            extra = detour(labels, paths[0])
            if extra >= 0:
                return f"extra {extra}"
        except Subdivide as error:
            pending.append(error.args[0])
    if pending:
        raise Subdivide(pending[0])
    raise ValueError(f"Unresolved cone {labels}")


def verify(labels, counts):
    try:
        counts[classify(labels)] += 1
    except Subdivide as error:
        for child in split(labels, error.args[0]):
            verify(child, counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-pairs", type=int, default=5)
    args = parser.parse_args()
    for k in range(3, args.max_pairs + 1):
        counts = Counter()
        n = 0
        for n, labels in enumerate(patterns(k), 1):
            verify(labels, counts)
        print(f"{k} pairs, {n} patterns, {counts.total()} cones", flush=True)
        for result, number in sorted(counts.items()):
            print(f"  {result:<12} {number}", flush=True)


if __name__ == "__main__":
    main()
