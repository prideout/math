# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check the six-length test and the witnesses.

See workbook/graceful-sliding/movable-lengths.md.
"""

import argparse
from itertools import groupby

from check_unit_leaf import trees


def moving(positions):
    n = len(positions)
    graph = [[] for _ in range(n + 1)]
    for d, i in enumerate(positions, 1):
        if not 0 <= i <= n - d:
            raise ValueError((d, i))
        graph[i].append(i + d)
        graph[i + d].append(i)

    path = {0: 0}
    todo = [0]
    for x in todo:
        for y in graph[x]:
            if y not in path:
                path[y] = path[x] | (1 << abs(y - x))
                todo.append(y)
    if len(todo) != n + 1:
        raise ValueError(f"Disconnected choice {positions}")
    result = set()
    for d, p in enumerate(positions, 1):
        # The path of an alternative position must use the old edge.
        for i in range(n + 1 - d):
            if i != p and (path[i] ^ path[i + d]) & (1 << d):
                result.add(d)
                break
    return result


def examples(n):
    # At N = 14, 15 some positions in the general construction collide.
    special = {
        (14, 4): (5, 1, 2, 3, 5, 3, 0, 0, 5, 4, 0, 0, 0, 0),
        (14, 5): (8, 1, 9, 7, 3, 4, 0, 6, 5, 0, 3, 2, 0, 0),
        (14, 11): (7, 1, 2, 7, 5, 3, 6, 0, 5, 4, 3, 0, 0, 0),
        (15, 4): (7, 1, 2, 5, 4, 5, 3, 0, 6, 5, 3, 0, 0, 0, 0),
        (15, 12): (7, 1, 2, 8, 6, 4, 0, 6, 0, 5, 4, 3, 0, 0, 0),
    }
    rows = {
        2: ((6, 4, 1, 2, 3, 5), {}),
        3: ((6, 1, 0, 2, 4, 5), {}),
        4: ((5, 1, 2, 3, 4, n - 11), {5: 5}),
        5: ((n - 9, n - 3, 2, 3, 6, 4), {8: 5, 1: 1}),
        6: ((n - 9, n - 3, 2, 3, 4, 0), {8: 5, 1: 1}),
        n - 3: ((6, 1, 2, n - 7, 4, n - 11), {5: 5, 3: 3}),
    }
    for d, (low, high) in rows.items():
        p = list(low) + [0] * (n - 6)
        for j, i in high.items():
            p[n - j - 1] = i
        yield d, special.get((n, d), tuple(p))


def test_set(n):
    return {2, 3, 4, 5, 6, n - 3}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=10)
    args = parser.parse_args()

    if moving((3, 1, 4, 2, 0, 3, 2, 0, 0)) != {1}:
        raise ValueError("N = 9 example")
    for n in range(14, 24):
        for d, p in examples(n):
            if len(p) != n or moving(p) & test_set(n) != {d}:
                raise ValueError((n, d, p))
    print("Threshold example and 60 witnesses verified.", flush=True)

    for n in range(10, args.max_n + 1):
        count = 0
        # trees chooses lengths in descending order, hence each
        # group consists of all unit completions of a fixed forest.
        for forest, group in groupby(trees(n + 1), key=lambda p: p[1:]):
            available = test_set(n)
            for p in group:
                available.intersection_update(moving(p))
            if not available:
                raise ValueError((n, forest))
            count += 1
        print(f"N = {n}, {count} forests checked.", flush=True)


if __name__ == "__main__":
    main()
