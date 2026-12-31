# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check the three progressions theorem by following actual exchanges.

Translate the extreme labels of S to 0 and k. In checking whether a
length leads out of a tree we ignore partners outside [0,k]. This only
removes possible exits. Scaling by at least 3 separates the labels.
"""

import argparse
from collections import Counter, defaultdict
from itertools import combinations


def forest_sides(labels, edges):
    """Connected components as bit sets. Return None for a cycle."""
    parts = {v: 1 << v for v in labels}
    for h, i in edges:
        left, right = parts[i], parts[i + h]
        if left == right:
            return None
        for v in labels:
            if parts[v] in (left, right):
                parts[v] = left | right
    return parts


def forests(labels, edges):
    """Enumerate two-tree forests with distinct lengths."""
    s = len(labels)

    def visit(index, selected, parts):
        if len(selected) == s - 2:
            yield tuple(selected), parts
            return
        stop = len(edges) - (s - 2 - len(selected)) + 1
        for j in range(index, stop):
            h, positions = edges[j]
            for i in positions:
                p, q = parts[i], parts[i + h]
                if p == q:
                    continue
                new = {v: p | q if w == p or w == q else w
                       for v, w in parts.items()}
                selected.append((h, i))
                yield from visit(j + 1, selected, new)
                selected.pop()

    yield from visit(0, [], {v: 1 << v for v in labels})


def classified(labels, tree, pairs, exits):
    """Test the conclusion independently, trying all cuts directly."""
    for cut in (None, *tree):
        inside = [e for e in tree if e != cut]
        parts = forest_sides(labels, inside)
        if not all(parts[i] == parts[j] == parts[j + h]
                   for h, i in inside for j in pairs[h]):
            continue
        ok = True
        for mask in set(parts.values()):
            piece = [v for v in labels if mask >> v & 1]
            if len(piece) == 1:
                continue
            p = piece[1] - piece[0]
            if piece != list(range(piece[0] % p, labels[-1] + 1, p)):
                ok = False
                break
            lengths = {h for h, i in inside if parts[i] == mask}
            if lengths != {v - piece[0] for v in piece[1:]}:
                ok = False
                break
        if not ok:
            continue
        if not cut:
            return 2
        h, _ = cut
        joins = {frozenset([parts[i], parts[i + h]]) for i in pairs[h]}
        if not exits[h] and len(pairs[h]) == len(joins) == 2:
            if all(len(edge) == 2 for edge in joins):
                return 3
    raise ValueError((labels, tree))


def check(labels, stats):
    k = labels[-1]
    all_labels = sum(1 << v for v in labels)
    pairs = defaultdict(list)
    for u, v in combinations(labels, 2):
        pairs[v - u].append(u)
    exits = {
        h: sum(1 << v for v in labels if any(
            0 <= w <= k and w not in labels for w in (v - h, v + h)
        ))
        for h in pairs
    }

    # Discard immediate exits, keeping the side at each old edge.
    left = {}
    for tree, parts in forests(labels, sorted(pairs.items(), reverse=True)):
        stats["total"] += 1
        if all(not exits[h] & parts[i] for h, i in tree):
            left[tree] = parts

    while left:
        start = next(iter(left))
        marked = {start: left[start][0]}
        bag = [start]
        opens = False
        for tree in bag:
            parts = left.pop(tree)
            unit = marked[tree]
            for idx, (h, i) in enumerate(tree):
                if len(pairs[h]) == 1:
                    continue
                # The tree not using this edge stays on its attachment.
                other = all_labels ^ parts[i]
                small = forest_sides(labels, tree[:idx] + tree[idx + 1:])
                for j in pairs[h]:
                    if i == j or small[j] == small[j + h]:
                        continue
                    new = tree[:idx] + ((h, j),) + tree[idx + 1:]
                    if new not in left and new not in marked:
                        opens = True
                        continue
                    merged = small[j] | small[j + h]
                    side = merged if merged & other else other
                    new_unit = side if unit == other else all_labels ^ side
                    if new in marked:
                        if marked[new] != new_unit:
                            opens = True
                    else:
                        marked[new] = new_unit
                        bag.append(new)
        if opens:
            stats["further"] += len(bag)
            continue
        for tree in bag:
            stats[classified(labels, tree, pairs, exits)] += 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--span", type=int, default=10)
    parser.add_argument("--size", type=int, default=7)
    args = parser.parse_args()
    print("span forests indirect-exit-or-swap two-pieces three-pieces")
    for k in range(1, args.span + 1):
        stats = Counter()
        for s in range(2, min(k + 1, args.size) + 1):
            for middle in combinations(range(1, k), s - 2):
                check((0, *middle, k), stats)
        print(k, stats["total"], stats["further"], stats[2], stats[3],
              flush=True)


if __name__ == "__main__":
    main()
