# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Certify unit-edge locks using slides of three lengths at a time."""

import argparse
from collections import Counter, defaultdict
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


def singleton_shapes(n, code):
    """Report which kinds of singleton ends a lock on n labels has.

    "1" isolates the missing length d as a label. "2" isolates label 1, has all
    longer edges at 0, and has d in the tree of 0. "swap" has two singleton ends.
    """
    trees = Components()
    trees.join(0, n - 1)
    missing = None
    last_incorrect = 0
    code //= n**2
    for d in range(2, n - 1):
        code, digit = divmod(code, n)
        if not digit:
            assert missing is None
            missing = d
            continue
        x = digit - 1
        trees.join(x, x + d)
        if x:
            last_incorrect = d
    assert missing is not None
    sizes = Counter(map(trees.find, range(n)))
    assert len(sizes) == 3
    isolated = {x for x in range(n) if sizes[trees.find(x)] == 1}

    # A singleton in a lock is an end. Deleting it leaves the unit
    # path connected after identifying the extremes.
    if missing in isolated:
        yield "1"
    if (1 in isolated and last_incorrect < missing
            and trees.find(missing) == trees.find(0)):
        # The other end meets length d at y, y + d with y >= 3.
        assert n - 1 - missing >= 3
        yield "2"
    if len(isolated) == 2:
        yield "swap"


def check(n, *, by_shape=False):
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
        return {key for key in groups.parent if groups.find(key) not in opened}

    total = len(free.parent)
    # Each lock is seen once for each additional movable length.
    assert incidence == total * (n - 4)
    left_fixed, left_free = residual(fixed), residual(free)
    assert left_free <= left_fixed
    if not by_shape:
        return total, len(direct), len(left_fixed), len(left_free)

    # Filter only after computing transfers. Intermediate locks can have
    # any shape, even when we ask about one kind of starting lock.
    rows = {name: [0] * 4 for name in ("1", "2", "swap")}
    for key in free.parent:
        for name in singleton_shapes(n, key):
            row = rows[name]
            row[0] += 1
            row[1] += key in direct
            row[2] += key in left_fixed
            row[3] += key in left_free
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-vertices", type=int, default=10)
    parser.add_argument(
        "--by-shape", action="store_true",
        help="report the two singleton shapes and locks with two singleton ends",
    )
    args = parser.parse_args()
    header = "locks  direct  left with d fixed  left with d variable"
    print("vertices  " + ("shape  " if args.by_shape else "") + header)
    for n in range(5, args.max_vertices + 1):
        if args.by_shape:
            for name, row in check(n, by_shape=True).items():
                print(n, name, *row, sep="\t", flush=True)
        else:
            print(n, *check(n), sep="\t", flush=True)


if __name__ == "__main__":
    main()
