# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check small slide graphs and the single-color homology presentations."""

import argparse
from itertools import combinations, product


def find(components, vertex):
    while components[vertex] != vertex:
        vertex = components[vertex]
    return vertex


def is_forest(vertex_count, edges):
    components = list(range(vertex_count))
    for left, right in edges:
        left = find(components, left)
        right = find(components, right)
        if left == right:
            return False
        components[left] = right
    return True


def slide_counts(vertex_count):
    lengths = range(1, vertex_count)
    choices = [range(vertex_count - length) for length in lengths]
    remaining = {
        positions
        for positions in product(*choices)
        if is_forest(
            vertex_count,
            ((start, start + length) for start, length in zip(positions, lengths)),
        )
    }
    trees = len(remaining)
    components = 0
    while remaining:
        components += 1
        pending = [remaining.pop()]
        while pending:
            positions = pending.pop()
            for index, starts in enumerate(choices):
                for start in starts:
                    other = positions[:index] + (start,) + positions[index + 1 :]
                    if other in remaining:
                        remaining.remove(other)
                        pending.append(other)
    return trees, components


def tree_paths(root, edges, edge_ids):
    paths = {root: (0, ())}
    incident = {}
    for edge_id in edge_ids:
        left, right, _ = edges[edge_id]
        incident.setdefault(left, []).append((right, edge_id))
        incident.setdefault(right, []).append((left, edge_id))
    pending = [root]
    while pending:
        vertex = pending.pop()
        for neighbor, edge_id in incident.get(vertex, ()):
            if neighbor in paths:
                continue
            mask, path = paths[vertex]
            paths[neighbor] = (mask | (1 << edges[edge_id][2]), (*path, edge_id))
            pending.append(neighbor)
    return paths


def boundary_counts(last_label, color):
    # Identify the last label with 0, retaining the original edge lengths.
    edges = [
        (left, right % last_label, right - left)
        for left, right in combinations(range(last_label + 1), 2)
        if right - left != last_label
    ]
    other_edges = [
        edge_id for edge_id, (_, _, length) in enumerate(edges) if length != color
    ]
    targets = [(left, right) for left, right, length in edges if length == color]
    good_trees = {}
    for edge_ids in combinations(other_edges, last_label - 1):
        if not is_forest(last_label, (edges[i][:2] for i in edge_ids)):
            continue
        for left, right in targets:
            mask, path = tree_paths(left, edges, edge_ids)[right]
            if mask.bit_count() != len(path):
                break
        else:
            good_trees[frozenset(edge_ids)] = len(good_trees)

    rank_basis = {}
    seen = set()
    singletons = set()
    for tree in good_trees:
        paths = {}
        for edge_id in other_edges:
            if edge_id in tree:
                continue
            left, right, length = edges[edge_id]
            if left not in paths:
                paths[left] = tree_paths(left, edges, tree)
            mask, path = paths[left][right]
            if mask.bit_count() == len(path) and not mask & (1 << length):
                continue
            unicyclic = tree | {edge_id}
            if unicyclic in seen:
                continue
            seen.add(unicyclic)
            column = 1 << good_trees[tree]
            for deleted in path:
                index = good_trees.get(unicyclic - {deleted})
                if index is not None:
                    column |= 1 << index
            if column.bit_count() == 1:
                singletons.add(column)
            while column:
                pivot = column.bit_length() - 1
                if pivot not in rank_basis:
                    rank_basis[pivot] = column
                    break
                column ^= rank_basis[pivot]
    return len(good_trees), len(singletons), len(good_trees) - len(rank_basis)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-vertices", type=int)
    parser.add_argument("--homology", action="store_true")
    args = parser.parse_args()
    if args.homology:
        print("vertices  color  good trees  singleton boundaries  dimension")
        for n in range(4, (args.max_vertices or 8) + 1):
            for color in (1, 2) if n % 2 == 0 else (1,):
                print(n, color, *boundary_counts(n - 1, color), sep="\t", flush=True)
    else:
        print("vertices  trees  slide components")
        for n in range(1, (args.max_vertices or 9) + 1):
            print(n, *slide_counts(n), sep="\t", flush=True)


if __name__ == "__main__":
    main()
