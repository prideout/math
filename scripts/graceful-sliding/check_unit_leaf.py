# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Construct and check slide paths to trees with a leaf on a short edge.

Represent a tree by the lower endpoints in increasing order of length.
The optional --tree argument traces one example instead of enumerating.
"""

import argparse
from itertools import pairwise

from check_small import is_forest


def trees(n):
    def visit(d, word):
        if d == 0:
            yield ()
            return
        for i, (x, y) in enumerate(zip(word, word[d:])):
            if x != y:
                child = word.replace(bytes([y]), bytes([x]))
                for shorter in visit(d - 1, child):
                    yield (*shorter, i)

    yield from visit(n - 1, bytes(range(n)))


def edges(tree):
    return [(p, p + d) for d, p in enumerate(tree, 1)]


def graph(tree, omit=1):
    adj = [set() for _ in range(len(tree) + 1)]
    for i, j in edges(tree):
        if j - i == omit:
            continue
        adj[i].add(j)
        adj[j].add(i)
    return adj


def component(adj, start, avoid=None):
    seen = {start}
    stack = [start]
    while stack:
        for y in adj[stack.pop()]:
            if y != avoid and y not in seen:
                seen.add(y)
                stack.append(y)
    return seen


def first_split(adj, source, target):
    for y in sorted(adj[source]):
        side = component(adj, y, source)
        if target in side:
            return abs(y - source), side
    raise AssertionError("No path")


def direct(adj, a, b, step=1, exclude=None):
    """Return a smallest retained piece and the two edges, if possible."""
    boundary = {
        x: x - step if x - step in a else x + step
        for x in b if x - step in a or x + step in a
    }
    best = None
    for x in sorted(b):
        for y in sorted(adj[x]):
            if y < x or y - x == exclude:
                continue
            k = y - x
            left = component(adj, x, y)
            if not (left & boundary.keys() and boundary.keys() - left):
                continue
            for u in sorted(b):
                for v in (u - k, u + k):
                    if v in a:
                        part = b - left if u in left else left
                        w = min(part & boundary.keys())
                        move = len(part), (w, boundary[w]), (u, v)
                        if best is None or move < best:
                            best = move
    return best


def shrink(adj, a, b, step=1):
    """Yield the prescribed edges, including possibly an unchanged edge."""
    move = direct(adj, a, b, step)
    if move is not None:
        yield from move[1:]
        return

    # Choose an edge between nonleaves, or the longest edge in a star.
    i, j = min(b), max(b)
    p = min(y - i for y in b if y > i)
    assert b == set(range(i, len(adj), p)) and i < p
    assert j in adj[i]
    if step == 1:
        internal = [(x, y) for x in b for y in adj[x] if x < y
                    and len(adj[x]) > 1 and len(adj[y]) > 1]
        if internal:
            i, j = min(internal)
    else:
        assert step == 2 and 2 <= i < j <= len(adj) - 3 and p >= 3
    n = len(adj) - 1

    def reach(x):
        return max(x, n - x)

    if reach(i) > reach(j):
        i, j = j, i
    w = next(
        x for x in (i - step, i + step)
        if all(abs(y - x) <= reach(i) for y in adj[x])
    )
    sign = w - i
    for target in (j + sign, i - sign):
        d, side = first_split(adj, w, target)
        shift = sign if target == j + sign else -sign
        assert (i + shift in side) != (j + shift in side)
        for x, y in ((i, j), (j, i)):
            for u in (x - step, x + step):
                for v in (y - d, y + d):
                    if v in a and (u in side) != (v in side):
                        yield x, u
                        yield y, v
                        yield i + shift, j + shift
                        return
    raise AssertionError("Both splits failed")


def perform(tree, moves):
    for x, y in moves:
        d = abs(x - y)
        p = min(x, y)
        if tree[d - 1] != p:
            tree = (*tree[:d - 1], p, *tree[d:])
            assert is_forest(len(tree) + 1, edges(tree))
            yield tree


def path(tree):
    adj = graph(tree)
    a = component(adj, 0)
    b = set(range(len(adj))) - a
    while len(b) > 1:
        moves = list(shrink(adj, a, b))
        assert 2 <= len(moves) <= 3
        for tree in perform(tree, moves):
            yield tree
        adj = graph(tree)
        a = component(adj, 0)
        old, b = b, set(range(len(adj))) - a
        assert b and b < old
    assert sum(next(iter(b)) in e for e in edges(tree)) == 1


def opposite(tree):
    """Grow B until a disjoint cut is reached, then shrink the new side."""
    adj = graph(tree)
    a = component(adj, 0)
    b = set(range(len(adj))) - a
    original = b
    while True:
        move = direct(adj, b, a)
        assert move is not None
        for tree in perform(tree, move[1:]):
            yield tree
        adj = graph(tree)
        a = component(adj, 0)
        old, b = b, set(range(len(adj))) - a
        if old.isdisjoint(b):
            break
        assert b > old
    assert b.isdisjoint(original)
    yield from path(tree)


def check(n):
    total = done = progression = longest = outside = 0
    for tree in trees(n):
        total += 1
        adj = graph(tree)
        b = set(range(n)) - component(adj, 0)
        if len(b) == 1:
            done += 1
        else:
            p = min(y - min(b) for y in b if y > min(b))
            progression += min(b) < p and b == set(range(min(b), n, p))
        steps = sum(1 for _ in path(tree))
        assert steps <= 2 * len(b) - 1
        longest = max(longest, steps)
        if n >= 4:
            route = list(opposite(tree))
            leaf = set(range(n)) - component(graph(route[-1]), 0)
            assert len(leaf) == 1 and leaf.isdisjoint(b)
            assert len(route) <= 2 * (n - len(b)) - 3
            outside = max(outside, len(route))
    return total, done, progression, longest, outside


def check_example():
    t = (8, 3, 1, 3, 1, 2, 0, 1, 0)
    assert len(list(path(t))) == 3
    ball = {t}
    for _ in range(2):
        for u in list(ball):
            for i in range(9):
                for p in range(9 - i):
                    v = (*u[:i], p, *u[i + 1:])
                    if is_forest(10, edges(v)):
                        ball.add(v)
    assert len(ball) == 32
    assert all(len(component(graph(v), 0)) <= 8 for v in ball)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-vertices", type=int, default=10)
    parser.add_argument("--tree", type=int, nargs="+")
    parser.add_argument("--opposite", action="store_true")
    args = parser.parse_args()
    if args.tree:
        t = tuple(args.tree)
        if (
            len(t) < 2 or any(x < 0 or y > len(t) for x, y in edges(t))
            or not is_forest(len(t) + 1, edges(t))
        ):
            parser.error("Expected a graceful tree on at least three vertices")
        if args.opposite and len(t) < 3:
            parser.error("A second leaf label requires at least four vertices")
        print(t)
        route = opposite(t) if args.opposite else path(t)
        for u, v in pairwise([t, *route]):
            (d,) = [i for i, (x, y) in enumerate(zip(u, v)) if x != y]
            print(v, edges(u)[d], "->", edges(v)[d])
        return

    check_example()
    print("vertices  trees  unit leaf  larger full class  longest in/out")
    for n in range(3, args.max_vertices + 1):
        print(n, *check(n), sep="\t", flush=True)


if __name__ == "__main__":
    main()
