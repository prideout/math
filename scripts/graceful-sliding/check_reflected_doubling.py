#!/usr/bin/env -S uv run --no-project
"""Check the three lifts in workbook/graceful-sliding/doubling.md."""

from itertools import combinations, pairwise
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
WORKBOOK = ROOT / "workbook" / "graceful-sliding" / "doubling.md"


def smaller_orders():
    """Put one star center at 0 and choose the other center and its leaves."""
    labels = set(range(1, 11))
    for b in range(1, 11):
        for c in labels - {b}:
            for leaves in combinations(labels - {b, c}, 4):
                edges = {(0, x) for x in labels - {b} - set(leaves)}
                edges.update(tuple(sorted((b, x))) for x in (*leaves, c))
                if {y - x for x, y in edges} == labels:
                    yield b, edges


def target_edges(row):
    """The five path labels are followed by 2, 1, 2 cherries and two leaves."""
    path = row[:5]
    yield from pairwise(path)
    rest = iter(row[5:])
    for x, cherries in zip(path, (2, 0, 1, 0, 2)):
        if not cherries:
            yield x, next(rest)
        for _ in range(cherries):
            y = next(rest)
            yield x, y
            yield y, next(rest)
            yield y, next(rest)
    assert not list(rest)


def project(x):
    return x // 2 if x % 2 else 10 - x // 2


def check():
    orders = list(smaller_orders())
    assert sorted(b for b, _ in orders) == [1, 2, 5]
    remaining = dict(orders)
    text = WORKBOOK.read_text().split("### The lifts\n", 1)[1]
    table = text.split("```text\n", 1)[1].split("```", 1)[0]
    for line in table.strip().splitlines()[1:]:
        b, *row = map(int, line.split())
        assert sorted(row) == list(range(22))
        edges = list(target_edges(row))
        assert sorted(abs(x - y) for x, y in edges) == list(range(1, 22))
        image = {tuple(sorted((project(x), project(y)))) for x, y in edges
                 if (x - y) % 2 == 0}
        assert image == remaining.pop(b)
        print(f"b = {b}: all 21 lengths and all 10 projected edges checked")
    assert not remaining


if __name__ == "__main__":
    check()
