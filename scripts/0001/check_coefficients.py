#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["networkx", "numba", "numpy"]
# ///
"""Check the computations in the sections "One extra label" and "A proof plan" of Note 0001.

For a tree T with m edges and n = m + 1 vertices, let D(T) be the product of all differences
s(u) - s(v) of vertex sums. By interpolation on the grid {0, ..., m}^m, the sum of sgn(x) D(T)
over all bijections x from the vertices to {0, ..., m} is c(T) 1! 2! ... m!, up to sign. Here x(v)
is the label of the edge from v to its parent, and the label of the root is not used. If n is a
prime, then n divides this sum if and only if it divides c(T). The sum a(T) is similar, but over
all bijections from the edges to {1, ..., m}.

The sums are computed modulo a prime. A sum that is not zero modulo the prime is not zero.
"""

import itertools
import math
from concurrent.futures import ProcessPoolExecutor

import networkx as nx
import numpy as np
from numba import int64, njit

PRIME = 2147483629
PARITY = np.array([i.bit_count() % 2 for i in range(1 << 13)])


@njit(int64(*[int64] * 7, *[int64[:]] * 4))
def signed_sum(v, used, odd, product, prime, low, high, parent, partial, sums, parity):
    """Sum over the labels of the vertices v, v + 1, ..., where children come before parents."""
    n = len(parent)
    total = 0
    for x in range(low, high + 1):
        if used >> x & 1:
            continue
        s = partial[v] + (x if v < n - 1 else 0)
        p = product
        for i in range(v):
            p = p * ((sums[i] - s) % prime) % prime
        sign = odd ^ parity[used >> x]
        if v == n - 1:  # x is the label that is not used, if there is one
            return -p if sign else p
        if p == 0:
            continue
        sums[v] = s
        partial[parent[v]] += x
        total += signed_sum(
            v + 1, used | 1 << x, sign, p, prime, low, high, parent, partial, sums, parity)
        partial[parent[v]] -= x
    if v == n - 1:  # all labels are used
        for i in range(v):
            product = product * ((sums[i] - partial[v]) % prime) % prime
        return -product if odd else product
    return total % prime


def tree_sums(edges):
    """The sums for c(T) and a(T), and the sum for c(T) modulo n."""
    tree = nx.Graph(edges)
    order = list(nx.dfs_postorder_nodes(tree, 0))
    up = {child: parent for parent, child in nx.bfs_edges(tree, 0)}
    parent = np.array([order.index(up[v]) for v in order[:-1]] + [0])
    n = len(order)
    partial, sums = np.zeros((2, n), int)
    return [signed_sum(0, 0, 0, 1, prime, low, n - 1, parent, partial, sums, PARITY) % prime
            for prime, low in ((PRIME, 0), (PRIME, 1), (n, 0))]


def reverses_edge(tree):
    """Whether an automorphism of the tree swaps the ends of an edge."""
    center = nx.center(tree)
    if len(center) == 1:
        return False
    halves = tree.copy()
    halves.remove_edge(*center)
    halves = [halves.subgraph(nx.node_connected_component(halves, v)).copy() for v in center]
    for half, root in zip(halves, center):
        nx.set_node_attributes(half, {v: v == root for v in half}, "root")
    return nx.is_isomorphic(*halves, node_match=lambda a, b: a["root"] == b["root"])


def has_monomial(edges, k=0):
    """Whether the product of all differences of labels and of vertex sums has a monomial in which
    every exponent is less than m + k, where m is the number of edges."""
    m = len(edges)
    forms = [{i: 1, j: -1} for i, j in itertools.combinations(range(m), 2)]
    for u, v in itertools.combinations(sorted(set(sum(edges, ()))), 2):
        forms.append({i: (u in e) - (v in e) for i, e in enumerate(edges) if (u in e) != (v in e)})
    poly = np.zeros((m + k,) * m, np.int64)
    poly[(0,) * m] = 1
    for form in forms:
        new = np.zeros_like(poly)
        for j, c in form.items():
            at = (slice(None),) * j
            new[(*at, slice(1, None))] += c * poly[(*at, slice(None, -1))]
        poly = new % PRIME
    return bool(poly.any())


if __name__ == "__main__":
    with ProcessPoolExecutor(6) as pool:
        for n in range(3, 12):
            trees = list(nx.nonisomorphic_trees(n))
            sums = list(pool.map(tree_sums, [list(t.edges()) for t in trees]))
            zero = [t for t, (c, _, _) in zip(trees, sums) if not c]
            reversible = [t for t in trees if reverses_edge(t)]
            odd_stars = [t for t in trees if n % 2 == 0 and nx.diameter(t) == 2]
            assert zero == [t for t in trees if t in reversible or t in odd_stars]
            assert [t for t, (_, a, _) in zip(trees, sums) if not a] == reversible
            print(f"{n} vertices: {len(trees)} trees, c = 0 for {len(zero)}, "
                  f"a = 0 for {len(reversible)}", flush=True)
            if n <= 5:
                scale = math.prod(map(math.factorial, range(n)))
                print("  |c| =", [min(c, PRIME - c) // scale for c, _, _ in sums])
            if n in (3, 5, 7, 11):
                print(f"  {n} divides c for {sum(not r for _, _, r in sums)}")
    with ProcessPoolExecutor(4) as pool:
        for n in (4, 6, 8):
            trees = [list(t.edges()) for t in nx.nonisomorphic_trees(n)]
            found = sum(pool.map(has_monomial, trees, itertools.repeat(2)))
            print(f"{n} vertices, two extra labels: {len(trees)} trees, monomial in {found}", flush=True)
        for n in range(4, 8):
            graphs = [list(g.edges()) for g in nx.graph_atlas_g()
                      if len(g) == n and g.number_of_edges() == n + 1 and nx.is_connected(g)]
            found = sum(pool.map(has_monomial, graphs))
            print(f"{n} vertices and {n + 1} edges: {len(graphs)} connected graphs, "
                  f"monomial in {found}", flush=True)
