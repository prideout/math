# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""The five-vertex coloring in workbook/graceful-sliding/homology.md."""

from collections import Counter
from itertools import combinations, product

COLORS = (
    ((0, 1), (1, 2), (2, 3), (3, 4)),
    ((0, 2), (1, 4)),
    ((0, 3), (2, 4)),
    ((0, 4), (1, 3)),
)
COLOR = {edge: c for c, group in enumerate(COLORS) for edge in group}


def paths(edges):
    """Map ordered vertex pairs to path colors, or return None on a cycle."""
    result = {(i, i): () for i in range(5)}
    for x, y in edges:
        if (x, y) in result:
            return None
        left = [(u, p) for (u, v), p in result.items() if v == x]
        right = [(v, p) for (u, v), p in result.items() if u == y]
        for u, a in left:
            for v, b in right:
                colors = (*a, COLOR[x, y], *b)
                result[u, v] = colors
                result[v, u] = colors[::-1]
    return result


def repeated(colors):
    return len(set(colors)) != len(colors)


def components(vertices, adjacent):
    left = set(vertices)
    while left:
        todo = [left.pop()]
        size = 0
        while todo:
            v = todo.pop()
            size += 1
            new = {w for w in left if adjacent(v, w)}
            left -= new
            todo.extend(new)
        yield size


def rank_one(forest, path):
    contacts = []
    for x, y in COLOR.keys() - set(forest):
        c = COLOR[x, y]
        if (x, y) in path:
            if repeated((*path[x, y], c)):
                return "loop"
        elif (0, x) in path:
            contacts.append((x, y, c))
        else:
            contacts.append((y, x, c))

    def allowed(a, b):
        u, v, c = a
        x, y, d = b
        return repeated((*path[u, x], *path[v, y], c, d))

    assert list(components(contacts, allowed)) == [len(contacts)]
    return "connected"


def main():
    assert set(COLOR) == set(combinations(range(5), 2))
    for group in COLORS:
        assert len(group) >= 2 and paths(group)
    for x, y in combinations(COLORS, 2):
        assert any(paths(t) for t in combinations(x + y, 4))

    def slide(a, b):
        return sum(x != y for x, y in zip(a, b)) == 1

    trees = [t for t in product(*COLORS) if paths(t)]
    sizes = sorted(components(trees, slide))
    assert sizes == [6, 8]
    links = Counter(
        rank_one(f, p) for f in combinations(COLOR, 3) if (p := paths(f))
    )
    assert links == {"loop": 81, "connected": 29}
    print("Component sizes", sizes)
    print("Rank-one links", dict(links))


if __name__ == "__main__":
    main()
