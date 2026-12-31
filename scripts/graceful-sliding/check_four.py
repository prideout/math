# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check the four-cycle argument in workbook/graceful-sliding/near-stars.md.

Each label is a tuple of its values at the generating rays of a cone.
All ray coefficients are strictly positive. A tree found in the
contracted graph works at EVERY integral point of the current cone.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from math import lcm


class Subdivide(Exception):
    """A comparison we could not decide on this cone."""


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def subtract(x, y):
    return tuple(a - b for a, b in zip(x, y))


def sign(x):
    if min(x) >= 0:
        return int(max(x) > 0)
    if max(x) <= 0:
        return -1
    raise Subdivide(x)


def split(cycle, form):
    """Replace either ray, or both, by the ray between them with form 0."""
    i = next(i for i, v in enumerate(form) if v < 0)
    j = next(j for j, v in enumerate(form) if v > 0)
    for remove in ((i,), (j,), (i, j)):
        def restrict(x):
            new = form[j] * x[i] - form[i] * x[j]
            return tuple(v for k, v in enumerate(x) if k not in remove) + (new,)

        yield tuple(map(restrict, cycle))


def complements(cycle):
    z, a, b, c = cycle
    labels = list(cycle)
    for x in (a, b, c):
        h = subtract(z, x)
        if all(sign(subtract(h, y)) for y in labels):
            labels.append(h)
    return tuple(labels)


def graph(n, labels):
    """Keep only joins valid on the whole cone. Vertex 0 is the root."""
    edges = []
    ambiguous = Counter()
    for d in labels:
        choices = set()
        for i, x in enumerate(labels, 1):
            for y in (subtract(x, d), add(x, d)):
                try:
                    if sign(y) < 0 or sign(subtract(n, y)) < 0:
                        continue
                    for j, t in enumerate(labels, 1):
                        if sign(subtract(y, t)) == 0:
                            break
                    else:
                        j = 0
                    choices.add(tuple(sorted((i, j))))
                except Subdivide as error:
                    ambiguous[error.args[0]] += 1
        edges.append(tuple(sorted(choices)))
    return tuple(edges), ambiguous


def start_tree(edges):
    """Choose parents reaching the root with the four prescribed tokens."""
    size = len(edges)
    tree = [None] * size
    reached = {0}
    tokens = (1, 2, 3, 0, *range(4, size))
    while len(reached) <= size:
        old = len(reached)
        for v, token in enumerate(tokens, 1):
            if v not in reached:
                for pair in edges[token]:
                    if v in pair and reached.intersection(pair):
                        tree[token] = pair
                        reached.add(v)
                        break
        if old == len(reached):
            return None
    return tuple(tree)


def orient(tree):
    """For each edge, find the far side as a bit mask and give out its token."""
    adj = [[] for _ in range(len(tree) + 1)]
    for token, (u, v) in enumerate(tree):
        adj[u].append((v, token))
        adj[v].append((u, token))
    sides = [0] * len(tree)
    tokens = [-1] * len(tree)

    def visit(u, parent):
        mask = 1 << u
        for v, token in adj[u]:
            if v != parent:
                tokens[v - 1] = token
                sides[token] = visit(v, u)
                mask |= sides[token]
        return mask

    reached = visit(0, -1)
    assert reached == (1 << len(adj)) - 1
    return tokens, sides


@lru_cache(maxsize=8192)
def distance(edges, allowed, limit):
    """A nonnegative answer certifies a path by breadth first search."""
    start = start_tree(edges)
    if start is None:
        return -1
    todo = [start]
    steps = {start: 0}
    for tree in todo:
        tokens, sides = orient(tree)
        moved = [i for i, t in enumerate(tokens) if i != t]
        if len(moved) <= 3 or all(tokens[i] == allowed[i] for i in moved):
            return steps[tree]
        for k, mask in enumerate(sides):
            for x, y in edges[k]:
                if ((mask >> x) ^ (mask >> y)) & 1:
                    other = tree[:k] + ((x, y),) + tree[k + 1:]
                    if other not in steps:
                        if limit and len(steps) >= limit:
                            return -1
                        steps[other] = steps[tree] + 1
                        todo.append(other)
    return -1


def check(n, labels, limit=0):
    # One token per active label. At index 0 sits the largest cycle
    # label z. Nondegenerate complementary tokens have sum z.
    z = labels[0]
    allowed = tuple(
        labels.index(t) if t in labels else -1
        for t in (subtract(z, x) for x in labels)
    )
    edges, ambiguous = graph(n, labels)
    steps = distance(edges, allowed, limit)
    if steps < 0 and ambiguous:
        raise Subdivide(ambiguous.most_common(1)[0][0])
    return steps


def verify_cone(cycle, counts):
    z, a, b, c = cycle
    try:
        if (sign(subtract(c, a)) < 0 and sign(subtract(a, b)) < 0
                and sign(subtract(z, add(add(a, a), b))) == 0):
            counts["exception"] += 1
            return
        n = add(z, c)
        if sign(subtract(a, b)) < 0 and sign(subtract(add(a, b), n)) > 0:
            n = add(a, b)
        steps = check(n, complements(cycle))
    except Subdivide as error:
        for child in split(cycle, error.args[0]):
            verify_cone(child, counts)
        return
    if steps < 0:
        raise ValueError(f"No path on cone {cycle}")
    counts["cones"] += 1
    counts["longest"] = max(counts["longest"], steps)


# When c < a < b and z = 2a+b, use the construction in the workbook.
# These are the small (a,c) needing the additional grid of multiples.
# Each row gives a, c, k, x. Only b <= lcm(k,x)+k needs a finite check.
GRIDS = (
    (2, 1, 3, 5), (3, 1, 2, 5), (3, 2, 4, 7), (4, 2, 3, 7),
    (5, 1, 2, 3), (5, 2, 3, 8), (7, 1, 2, 5), (7, 2, 3, 4),
    (11, 2, 3, 8), (13, 2, 3, 10), (17, 2, 3, 14),
)


def small_path(a, b, c):
    z = 2 * a + b
    n = z + c
    cycle = tuple((v,) for v in (z, a, b, c))
    # A limit only rejects that choice of auxiliary labels. Success
    # requires a path with an explicit cut test at every step.
    for size in range(5):
        for active in (cycle, complements(cycle)):
            spare = [(i,) for i in range(1, n) if (i,) not in active]
            for extra in combinations(spare, size):
                steps = check((n,), active + extra, 3000)
                if steps >= 0:
                    return steps
    raise ValueError(f"No path at {(a, b, c)}")


def main():
    unit = [tuple(int(i <= j) for i in range(4)) for j in range(4)]
    counts = Counter()
    for ordering in permutations(unit[:3]):
        verify_cone((unit[3], *ordering), counts)
    print(f"{counts['cones']} cones, {counts['exception']} exceptional, "
          f"longest path {counts['longest']} slides")

    lengths = []
    for a, c, k, x in GRIDS:
        h = lcm(k, x) + k
        assert k == abs(x - a) and 0 < x <= 2 * a + c
        assert all(t % k and t % x for t in (a, c))
        assert (2 * a) % x
        for b in range(a + 1, h + 1):
            lengths.append(small_path(a, b, c))
    print(f"{len(lengths)} small cases, longest path {max(lengths)} slides")


if __name__ == "__main__":
    main()
