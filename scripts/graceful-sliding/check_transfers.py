# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Certify unit-edge locks using slides of three lengths at a time."""

import argparse
from collections import defaultdict
from functools import cache
from itertools import product


class Components:
    def __init__(self):
        self.parent = {}

    def find(self, x):
        self.parent.setdefault(x, x)
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def join(self, x, y):
        self.parent[self.find(x)] = self.find(y)


def skeletons(n):
    """Forests on n labels with 1 and two other lengths omitted.

    Encode a forest by a base-n integer. Digit d stores 1 plus the lower
    endpoint for length d, or 0 if missing. The edge of length n-1 is fixed.
    """
    def visit(d, word, code, missing):
        if d == 1:
            if len(missing) == 2:
                yield word, code, missing
            return
        if len(missing) < 2:
            yield from visit(d - 1, word, code, (*missing, d))
        if d - 2 < 2 - len(missing):
            return
        place = n**d
        for pos, (x, y) in enumerate(zip(word, word[d:]), 1):
            if x == y:
                continue
            child = word.replace(bytes([y]), bytes([x]))
            yield from visit(d - 1, child, code + pos * place, missing)

    yield from visit(n - 2, bytes(range(n - 1)) + b"\0", 0, ())


def tree(triple):
    # Three distinct edges on four vertices form a tree unless a
    # triangle leaves one vertex unused.
    return len(set(triple)) == 3 and len(set().union(*triple)) == 4


def slide_components(trees):
    groups = Components()
    for axis in range(3):
        pending = {}
        for t in trees:
            fixed = t[:axis] + t[axis + 1 :]
            groups.join(t, pending.setdefault(fixed, t))
    return groups


@cache
def locks(choices):
    """For each locked two-length problem, return the two global classes
    inside the three-length graph, allowing them to coincide.
    """
    trees = [t for t in product(*choices) if tree(t)]
    whole = slide_components(trees)
    result = []
    for axis in (1, 2):
        for edge in choices[axis]:
            line = [t for t in trees if t[axis] == edge]
            local = slide_components(line)
            parts = {local.find(t) for t in line}
            if len(parts) > 1:
                assert len(parts) == 2
                result.append((axis, edge, frozenset(map(whole.find, parts))))
    return result


def check(n):
    fixed, free = Components(), Components()
    direct = set()
    incidence = 0
    for word, code, missing in skeletons(n):
        symbols = dict.fromkeys(word)
        names = dict(zip(symbols, range(4)))
        a = tuple(map(names.__getitem__, word))
        positions = []
        for d in (1, *missing):
            group = defaultdict(list)
            for pos, (x, y) in enumerate(zip(a, a[d:]), 1):
                if x != y:
                    group[min(x, y), max(x, y)].append(pos)
            positions.append(group)

        representatives = {}
        choices = tuple(tuple(sorted(group)) for group in positions)
        for axis, edge, classes in locks(choices):
            place = n ** missing[axis - 1]
            for pos in positions[axis][edge]:
                key = code + pos * place
                incidence += 1
                if len(classes) == 1:
                    direct.add(key)
                same_length = representatives.setdefault((axis, classes), key)
                fixed.join(key, same_length)
                free.join(key, representatives.setdefault(classes, key))

    def residual(groups):
        opened = {groups.find(key) for key in direct}
        return sum(groups.find(key) not in opened for key in groups.parent)

    total = len(free.parent)
    # Each lock is seen once for each additional movable length.
    assert incidence == total * (n - 4)
    return total, len(direct), residual(fixed), residual(free)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-vertices", type=int, default=10)
    args = parser.parse_args()
    print("vertices  locks  direct  left with d fixed  left with d variable")
    for n in range(5, args.max_vertices + 1):
        print(n, *check(n), sep="\t", flush=True)


if __name__ == "__main__":
    main()
