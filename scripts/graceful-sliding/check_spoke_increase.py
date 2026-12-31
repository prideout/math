# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check the 26-vertex obstruction to monotone spoke reduction."""

from itertools import product

from check_small import is_forest


START = (12, 1, 10, 10, 15, 15, 15, 7, 6, 5, 8, 11, 3, 10, 0, 9, 0, 0, 0,
         3, 4, 3, 2, 0, 0)
N = len(START)
SPOKES = {15, 16, 17, 18, 19, 21, 22, 23, 24}
ESCAPE = ((5, 20), (15, 5), (5, 1), (2, 4), (22, 1), (21, 2), (23, 1),
          (5, 4), (16, 7))


def spokes(p):
    return {d for d, x in enumerate(p[:-1], 1) if x == 0 or x + d == N}


def tree(p):
    # There are N edges on N+1 labels, so acyclicity suffices.
    assert len(p) == N and all(0 <= x <= N - d for d, x in enumerate(p, 1))
    return is_forest(N + 1, ((x, x + d) for d, x in enumerate(p, 1)))


def change(p, d, x):
    assert p[d - 1] != x
    return p[:d - 1] + (x,) + p[d:]


def family():
    """Attach three labels in order by lengths 12, 3, 4 and the last by 1."""
    for free in range(11, 15):
        a, b, c = sorted(set(range(11, 15)) - {free})
        for unit, three, four in product((free - 1, free), (b - 3, b),
                                          (c - 4, c)):
            p = list(START)
            p[0], p[2], p[3], p[11] = unit, three, four, a
            yield tuple(p)


def check_escape(p):
    for (d, x), count in zip(ESCAPE, (10, 9, 8, 8, 7, 6, 5, 5, 4), strict=True):
        p = change(p, d, x)
        assert tree(p) and len(spokes(p)) == count
    assert all(x + d < N for d, x in enumerate(p[:-1], 1))


def main():
    assert N == 25 and tree(START)
    reached = {START}
    queue = [START]
    directed = 0
    for p in queue:
        assert spokes(p) == SPOKES
        assert sum(x == 0 for x in p) == 6
        assert sum(x + d == N for d, x in enumerate(p, 1)) == 5
        check_escape(p)
        for d, old in enumerate(p, 1):
            for x in range(N - d + 1):
                if x == old:
                    continue
                other = change(p, d, x)
                if not tree(other):
                    continue
                assert spokes(other) >= SPOKES, (p, d, x)
                if spokes(other) == SPOKES:
                    directed += 1
                    if other not in reached:
                        reached.add(other)
                        queue.append(other)
    assert reached == set(family()) and len(reached) == 32
    assert directed == 2 * 68
    print(f"{len(reached)} trees, {directed // 2} undirected slides, "
          "no decrease, 9 slides to a leaf at 25 from every tree")


if __name__ == "__main__":
    main()
