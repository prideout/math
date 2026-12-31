# /// script
# requires-python = ">=3.11"
# dependencies = ["python-sat==1.9.dev25"]
# ///

"""Check the rank-two links in workbook/graceful-sliding/rank-two-links.md.

After the repeated length theorem and the bridge lemma we need only
consider rainbow three-component forests whose edges are bridges on
adjoining every pair of their own length. Use SAT to enumerate such
forests, then do the homology calculation directly.
"""

import argparse
from itertools import combinations, product

from pysat.formula import IDPool
from pysat.solvers import Solver


def forests(n, gap):
    """Yield (edges, multiplicity) on labels 0,...,n, omitting 1 and gap."""
    var = IDPool().id
    lengths = [d for d in range(2, n + 1) if d != gap]
    cuts = {d: [var(("cut", d, i)) for i in range(n + 1)] for d in lengths}
    edges = {
        d: [var(("edge", d, i)) for i in range(n + 1 - d)] for d in lengths
    }
    with Solver(name="cadical195") as solver:
        add = solver.add_clause
        multiplicity = 1
        if n - 1 in edges:
            # Reflect to put the second-longest edge at zero.
            add([edges[n - 1][0]])
            multiplicity = 2
        for d in lengths:
            add([-cuts[d][0]])
            add(edges[d])
            for p, q in combinations(edges[d], 2):
                add([-p, -q])
            for i, e in enumerate(edges[d]):
                # The chosen edge is the sole d-pair crossing this
                # cut. No other chosen edge can cross it either.
                x, y = cuts[d][i], cuts[d][i + d]
                add([-e, x, y])
                add([-e, -x, -y])
                add([e, -x, y])
                add([e, x, -y])
                for k in lengths:
                    if d != k:
                        u, v = cuts[k][i], cuts[k][i + d]
                        add([-e, -u, v])
                        add([-e, u, -v])
        while solver.solve():
            model = set(solver.get_model())
            chosen = {
                d: next(i for i, e in enumerate(edges[d]) if e in model)
                for d in lengths
            }
            yield [(i, i + d) for d, i in chosen.items()], multiplicity
            # Block the edge set, since a cut can have many extensions.
            add([-edges[d][i] for d, i in chosen.items()])


def components(n, edges):
    """In each tree label each vertex by the length mask on its root path."""
    graph = [[] for _ in range(n + 1)]
    for i, j in edges:
        graph[i].append(j)
        graph[j].append(i)

    trees = []
    seen = set()
    for i in range(n + 1):
        if i in seen:
            continue
        tree = {i: 0}
        todo = [i]
        while todo:
            x = todo.pop()
            for y in graph[x]:
                if y not in tree:
                    tree[y] = tree[x] | (1 << abs(x - y))
                    todo.append(y)
        seen.update(tree)
        trees.append(tree)
    assert len(trees) == 3
    return trees


def repeats(*masks):
    union = 0
    for mask in masks:
        if mask & union:
            return True
        union |= mask
    return False


def classes(left, right):
    """Transitive closure of allowed parallel pairs between two trees."""
    parts = []
    for a, b in product(left, right):
        length = 1 << abs(a - b)
        x, y = left[a], right[b]
        merged = [(x, y, length)]
        for i in reversed(range(len(parts))):
            if any(repeats(x ^ u, y ^ v, length, k) for u, v, k in parts[i]):
                merged.extend(parts.pop(i))
        parts.append(merged)
    return parts


def allowed(x, y, z):
    # Each path inside a tree is the symmetric difference of two root
    # paths. Each length occurs at most once in the whole forest.
    for (a, b, d), (u, c, e), (v, w, f) in product(x, y, z):
        if repeats(a ^ w, b ^ u, c ^ v, d, e, f):
            return True
    return False


def check(n, edges):
    a, b, c = components(n, edges)
    x, y, z = classes(a, b), classes(b, c), classes(c, a)
    nx, ny, nz = len(x), len(y), len(z)
    rows = {}
    absent = 0
    for i, j, k in product(range(nx), range(ny), range(nz)):
        if not allowed(x[i], y[j], z[k]):
            absent += 1
            continue
        # Binary boundary. Give each part of the edge set its own range.
        row = 1 << (i * ny + j)
        row |= 1 << (nx * ny + j * nz + k)
        row |= 1 << (nx * ny + ny * nz + k * nx + i)
        while row:
            pivot = row.bit_length()
            if pivot not in rows:
                rows[pivot] = row
                break
            row ^= rows[pivot]
    dimension = nx * ny + ny * nz + nz * nx - nx - ny - nz + 1
    if len(rows) != dimension:
        raise ValueError(f"rank-two obstruction on {n + 1} vertices: {edges}")
    return absent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-vertices", type=int, default=14)
    args = parser.parse_args()
    print("vertices | forests | forests missing a triangle", flush=True)
    for n in range(3, args.max_vertices):
        total = missing = 0
        for gap in range(2, n):
            for edges, weight in forests(n, gap):
                total += weight
                if check(n, edges):
                    missing += weight
        print(n + 1, total, missing, sep=" | ", flush=True)


if __name__ == "__main__":
    main()
