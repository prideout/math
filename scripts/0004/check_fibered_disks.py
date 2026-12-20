#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Check the finite steps of the fibered-disk theorem in workbook/slice-ribbon-conjecture.md.

Uses only the Python standard library and exact integer arithmetic. Each check
recomputes a step of the written proof by brute force, on a bounded range. The
checks support the proof, and they do not replace it:

1. Tree lemma: if a graph automorphism g fixes a vertex and det(g - 1) = +-1 on
   H_1, the graph is a tree. The fixed vertex is needed (the theta graph).
2. Finite-order elements of GL_2(Z) with det(g - 1) = +-1 have order 6.
3. Matrices in SL_2(Z) that preserve two different lines up to sign are +-1.
4. Cyclotomic products of degree 4 with value +-1 at t = 1.
5. Periodic maps of a genus-2 surface with characteristic polynomial
   (t^2 - t + 1)^2: the quotient is S^2(2,2,3,3) and the rotation data cancel.
6. The (2,1)-cable of the figure-eight knot: its closed monodromy extends over a
   3-manifold M, but the cokernel of Phi - 1 on H_1(M) is Z/2, not 0.
"""

from __future__ import annotations

from itertools import combinations_with_replacement, permutations, product
from math import gcd

Matrix = list[list[int]]
Poly = list[int]  # coefficients, constant term first


def det(m: Matrix) -> int:
    """Determinant by fraction-free (Bareiss) elimination."""
    a = [row[:] for row in m]
    n, sign, prev = len(a), 1, 1
    for k in range(n - 1):
        if a[k][k] == 0:
            pivot = next((i for i in range(k + 1, n) if a[i][k]), None)
            if pivot is None:
                return 0
            a[k], a[pivot], sign = a[pivot], a[k], -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = (a[i][j] * a[k][k] - a[i][k] * a[k][j]) // prev
        prev = a[k][k]
    return sign * a[-1][-1] if n else 1


def minus_identity(m: Matrix) -> Matrix:
    return [[x - (i == j) for j, x in enumerate(row)] for i, row in enumerate(m)]


def mul(a: Matrix, b: Matrix) -> Matrix:
    return [[sum(x * y for x, y in zip(r, c)) for c in zip(*b)] for r in a]


def poly_mul(p: Poly, q: Poly) -> Poly:
    out = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i + j] += x * y
    return out


def char_poly(m: Matrix) -> Poly:
    """Characteristic polynomial det(t - m), by Faddeev-LeVerrier."""
    n = len(m)
    coeffs = [1]
    aux = [[0] * n for _ in range(n)]
    for k in range(1, n + 1):
        aux = [[x + coeffs[-1] * (i == j) for j, x in enumerate(r)] for i, r in enumerate(aux)]
        aux = mul(m, aux)
        trace = sum(aux[i][i] for i in range(n))
        assert trace % k == 0
        coeffs.append(-trace // k)
    return coeffs[::-1]


# --- 1. Tree lemma -----------------------------------------------------------


def edge_orbits(sigma: tuple[int, ...], copies: int):
    """Edge orbits over the vertex permutation sigma: lists (tail, head, sign).

    Edge i of the orbit maps to edge i + 1. The sign of the last step is -1 if the
    orbit closes up with its orientation reversed.
    """
    n, seen = len(sigma), set()
    for u, w in product(range(n), repeat=2):
        if (u, w) in seen:
            continue
        walk, (a, b) = [(u, w)], (sigma[u], sigma[w])
        while (a, b) not in ((u, w), (w, u)):
            walk.append((a, b))
            a, b = sigma[a], sigma[b]
        seen.update(walk)
        seen.update((y, x) for x, y in walk)
        # A loop can close up with either orientation.
        signs = {1, -1} if u == w else {1 if (a, b) == (u, w) else -1}
        for sign in signs:
            for k in range(1, copies + 1):
                yield [(walk * k)[i] if sign == 1 or (i // len(walk)) % 2 == 0
                       else (walk * k)[i][::-1] for i in range(len(walk) * k)], sign**k


def homology_det(n: int, orbits) -> tuple[int, int] | None:
    """(rank of H_1, det(g - 1) on H_1), or None for a disconnected graph."""
    edges, image = [], []
    for orbit, sign in orbits:
        start = len(edges)
        edges += orbit
        for i in range(len(orbit)):
            last = i == len(orbit) - 1
            image.append((start, sign) if last else (start + i + 1, 1))
    parent: dict[int, tuple[int, int, int] | None] = {0: None}
    queue, tree = [0], set()
    while queue:
        x = queue.pop()
        for e, (a, b) in enumerate(edges):
            for y, z, s in ((a, b, 1), (b, a, -1)):
                if y == x and z not in parent:
                    parent[z] = (x, e, s)
                    tree.add(e)
                    queue.append(z)
    if len(parent) < n:
        return None
    free = [e for e in range(len(edges)) if e not in tree]

    def path(v: int) -> dict[int, int]:  # chain with boundary v - 0
        chain: dict[int, int] = {}
        while (step := parent[v]) is not None:
            v, e, s = step
            chain[e] = chain.get(e, 0) + s
        return chain

    rows = []
    for e in free:
        cycle = {e: 1}
        for v, s in ((edges[e][0], 1), (edges[e][1], -1)):
            for f, c in path(v).items():
                cycle[f] = cycle.get(f, 0) + s * c
        moved: dict[int, int] = {}
        for f, c in cycle.items():
            target, s = image[f]
            moved[target] = moved.get(target, 0) + s * c
        rows.append([moved.get(f, 0) for f in free])
    return len(free), det(minus_identity(rows))


def check_tree_lemma(max_vertices: int = 5, max_orbits: int = 4, max_edges: int = 9) -> None:
    graphs = trees = 0
    for n in range(1, max_vertices + 1):
        cycle_types = set()
        for tail in permutations(range(1, n)):
            sigma = (0, *tail)
            lengths, left = [], set(range(n))
            while left:
                x, k = min(left), 0
                while x in left:
                    left.remove(x)
                    x, k = sigma[x], k + 1
                lengths.append(k)
            if (key := tuple(sorted(lengths))) in cycle_types:
                continue
            cycle_types.add(key)
            pool = list(edge_orbits(sigma, copies=3))
            for r in range(max_orbits + 1):
                for orbits in combinations_with_replacement(pool, r):
                    if sum(len(o) for o, _ in orbits) > max_edges:
                        continue
                    if (result := homology_det(n, orbits)) is None:
                        continue
                    graphs += 1
                    rank, d = result
                    if abs(d) == 1:
                        assert rank == 0, (sigma, orbits)
                        trees += 1
    print(f"1. tree lemma: {graphs} graphs with automorphism, {trees} have det +-1, all trees")
    # Theta graph: swap the two vertices and rotate the three edges.
    theta = homology_det(2, [([(0, 1), (1, 0), (0, 1)], -1)])
    assert theta == (2, 1)
    print("   without a fixed vertex it fails: theta graph, order 6, det =", theta[1])


# --- 2, 3. Small matrices ----------------------------------------------------


def check_small_matrices(bound: int = 4) -> None:
    one = [[1, 0], [0, 1]]
    orders: dict[int, set[int]] = {}
    for a, b, c, d in product(range(-bound, bound + 1), repeat=4):
        if abs(a * d - b * c) != 1:
            continue
        m, power, order = [[a, b], [c, d]], [[a, b], [c, d]], 1
        while power != one and order < 13:
            power, order = mul(power, m), order + 1
        if power == one:
            orders.setdefault(order, set()).add(abs(det(minus_identity(m))))
    assert sorted(orders) == [1, 2, 3, 4, 6]
    assert [k for k, values in orders.items() if 1 in values] == [6]
    print("2. |det(g - 1)| for finite order in GL_2(Z):", dict(sorted(orders.items())))

    lines = [(x, y) for x, y in product(range(-bound, bound + 1), repeat=2)
             if gcd(x, y) == 1 and (x, y) > (0, 0)]
    for a, b, c, d in product(range(-bound, bound + 1), repeat=4):
        if a * d - b * c != 1:
            continue
        kept = [v for v in lines
                if (a * v[0] + b * v[1], c * v[0] + d * v[1]) in (v, (-v[0], -v[1]))]
        if len(kept) >= 2:
            assert (b, c) == (0, 0) and a == d and abs(a) == 1
    print("3. SL_2(Z) matrices preserving two lines up to sign are +-1")


# --- 4. Cyclotomic polynomials -----------------------------------------------


def cyclotomic(n: int) -> Poly:
    quotient = [-1] + [0] * (n - 1) + [1]
    for k in range(1, n):
        if n % k == 0:
            divisor, out, rest = cyclotomic(k), [], quotient[:]
            while len(rest) >= len(divisor):
                lead = rest[-1]
                out.append(lead)
                for i, x in enumerate(reversed(divisor)):
                    rest[-1 - i] -= lead * x
                rest.pop()
            assert not any(rest)
            quotient = out[::-1]
    return quotient


def check_cyclotomic() -> None:
    small = {n: cyclotomic(n) for n in range(1, 31) if len(cyclotomic(n)) <= 5}
    found = []
    for r in range(1, 5):
        for combo in combinations_with_replacement(sorted(small), r):
            p = [1]
            for n in combo:
                p = poly_mul(p, small[n])
            if len(p) == 5 and abs(sum(p)) == 1:
                found.append(combo)
    assert found == [(10,), (12,), (6, 6)]
    print("4. degree-4 cyclotomic products with value +-1 at t = 1:", found)


# --- 5. Periodic maps of a genus-2 surface -----------------------------------


def check_periodic_maps() -> None:
    target = {1: 2, 2: -2, 3: -4, 4: -2, 5: 2}  # traces for (t^2 - t + 1)^2
    block = [[0, -1], [1, 1]]
    power = block
    for k in range(1, 6):
        assert 2 * (power[0][0] + power[1][1]) == target[k]
        power = mul(power, block)
    found = set()
    for h in range(3):
        for r in range(9):
            for images in combinations_with_replacement(range(1, 6), r):
                orders = [6 // gcd(6, x) for x in images]
                # Riemann-Hurwitz: -2 = 6 (2 - 2h - sum(1 - 1/n_i))
                if -2 != 6 * (2 - 2 * h) - sum(6 - 6 // n for n in orders):
                    continue
                if sum(images) % 6 or (h == 0 and gcd(6, *images) != 1):
                    continue
                fixed = {k: sum(6 // n for n in orders if k % (6 // n) == 0) for k in target}
                if all(2 - fixed[k] == target[k] for k in target):
                    found.add((h, tuple(sorted(orders)), images))
    assert found == {(0, (2, 2, 3, 3), (2, 3, 3, 4))}
    for _, _, images in found:
        assert sorted(images) == sorted(-x % 6 for x in images)
    print("5. periodic genus-2 maps with that polynomial: genus, cone orders, data =", *found)


# --- 6. The (2,1)-cable of the figure-eight knot -----------------------------


def check_figure_eight_cable() -> None:
    root = [[1, 1], [1, 0]]  # reverses orientation
    monodromy = mul(root, root)
    assert monodromy == [[2, 1], [1, 1]] and det(root) == -1
    swap = [[0, 0, 2, 1], [0, 0, 1, 1], [1, 0, 0, 0], [0, 1, 0, 0]]
    assert char_poly(swap) == [1, 0, -3, 0, 1]  # Alexander polynomial of the cable
    assert poly_mul([-1, -1, 1], [-1, 1, 1]) == [1, 0, -3, 0, 1]
    # H_1(M) = H_1(T^2) + Z. Phi acts by the root and reverses the last generator.
    phi = [[1, 1, 0], [1, 0, 0], [0, 0, -1]]
    assert abs(det(minus_identity(phi))) == 2
    print("6. (2,1)-cable of 4_1: |coker(Phi - 1)| on H_1(M) =", abs(det(minus_identity(phi))))


if __name__ == "__main__":
    check_tree_lemma()
    check_small_matrices()
    check_cyclotomic()
    check_periodic_maps()
    check_figure_eight_cable()
    print("All checks passed.")
