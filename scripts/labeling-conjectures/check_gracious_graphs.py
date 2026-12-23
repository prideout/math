#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["networkx", "ortools"]
# ///
"""Smallest gracious ranges of some graphs with cycles.

For each graph with m edges, find the smallest excess N - m such that there is
an injective labeling by 0, ..., N with distinct edge lengths in which every
vertex on one side is smaller than its neighbors. A constraint solver finds the
labeling, or proves that there is none, and each labeling is checked again.
"""

from __future__ import annotations

from concurrent.futures import ProcessPoolExecutor

import networkx as nx
from ortools.sat.python import cp_model

SECONDS = 25  # per range, with two threads


def solve(
    g: nx.Graph, upper: dict, top: int, ends: tuple | None
) -> dict | None | str:
    model = cp_model.CpModel()
    f = {v: model.new_int_var(0, top, str(v)) for v in g}
    model.add_all_different(list(f.values()))
    lengths = []
    for x, y in g.edges():
        if upper[x]:
            x, y = y, x
        d = model.new_int_var(1, top, "")
        model.add(d == f[y] - f[x])
        lengths.append(d)
    model.add_all_different(lengths)
    if ends:
        model.add(f[ends[0]] == 0)
        model.add(f[ends[1]] == top)
        # The paths can be exchanged, so order them by their first vertices.
        first = [f[v] for v in g[ends[0]]]
        for a, b in zip(first, first[1:]):
            model.add(a < b)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = SECONDS
    solver.parameters.num_workers = 2
    status = solver.solve(model)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        labels = {v: solver.value(f[v]) for v in g}
        assert len(set(labels.values())) == len(g)
        signed = [
            (labels[y] - labels[x]) * (-1 if upper[x] else 1) for x, y in g.edges()
        ]
        assert min(signed) > 0 and len(set(signed)) == len(signed)
        assert min(labels.values()) >= 0 and max(labels.values()) <= top
        return labels
    return None if status == cp_model.INFEASIBLE else "unknown"


def theta(paths: int, length: int) -> nx.Graph:
    """Disjoint paths of the same length between two vertices "s" and "t"."""
    g = nx.Graph()
    for i in range(paths):
        nx.add_path(g, ["s", *((i, j) for j in range(1, length)), "t"])
    return g


def excess(job: tuple[str, nx.Graph, tuple | None]) -> tuple[str, int, str]:
    name, g, ends = job
    upper = nx.bipartite.color(g)
    if ends and upper[ends[0]]:
        upper = {v: 1 - side for v, side in upper.items()}
    m = g.number_of_edges()
    top = max(m, len(g) - 1)
    while True:
        found = solve(g, upper, top, ends)
        if found == "unknown":
            return name, m, f"at least {top - m} (time limit)"
        if found:
            return name, m, str(top - m)
        top += 1


def main() -> None:
    jobs = [(f"cycle {k}", nx.cycle_graph(k), None) for k in range(4, 15, 2)]
    jobs += [
        (f"grid {a} x {b}", nx.grid_2d_graph(a, b), None)
        for a, b in ((2, 3), (3, 3), (3, 4), (3, 5), (4, 4))
    ]
    jobs += [("cube", nx.hypercube_graph(3), None)]
    jobs += [
        (f"{k} paths of length 3, ends at 0 and N", theta(k, 3), ("s", "t"))
        for k in range(2, 9)
    ]
    jobs += [
        (f"{k} paths of length 5, ends at 0 and N", theta(k, 5), ("s", "t"))
        for k in range(2, 5)
    ]
    with ProcessPoolExecutor(max_workers=5) as pool:
        # Start with the large graphs, which take the longest.
        jobs.sort(key=lambda job: -job[1].number_of_edges())
        for name, m, result in sorted(pool.map(excess, jobs)):
            print(f"{name}: m = {m}, excess {result}")


if __name__ == "__main__":
    main()
