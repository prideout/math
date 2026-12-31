# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check the decreases in 'A first spoke at a lexicographic minimum'."""

import argparse
from collections import Counter

from check_unit_leaf import component, edges, first_split, graph, perform, trees


def branch(tree, m):
    """Cut 0,m and try the two positions at each nonspoke edge."""
    adj = graph(tree, m)
    a = component(adj, 0)
    contacts = [(i, i + m) for i in range(len(tree) + 1 - m)
                if (i == 0 or i >= m) and (i in a) != (i + m in a)]
    for d, (x, y) in enumerate(edges(tree), 1):
        if x == 0:
            continue
        assert d > m and x >= m
        part = component(adj, x, y)
        for i in (0, m):
            if i >= x or (i in a) == (i + d in a):
                continue
            # Compare the two endpoints on the side containing x.
            for u, v in contacts:
                if ((u in part or v in part)
                        != (i in part or i + d in part)):
                    return [(u, v), (i, i + d)]
    raise AssertionError("nontrivial branch without a decrease")


def chain(c, q):
    """Scale the binary star addition chain for q to end at c."""
    s = c // q
    i = s
    for digit in bin(q)[3:]:
        yield i, i + i
        i += i
        if digit == "1":
            yield s, i + s
            i += s
    assert i == c


def double_star(c, s):
    """Reverse the Euclidean algorithm on one complementary pair."""
    a, b = sorted((s, c - s))
    moves = []
    if a == b:
        yield (a, c)
        return
    while True:
        h = b - a
        # Record the position before each move toward the star.
        moves.append((b, a + b))
        if h != a:
            moves.append((0, h))
        moves.append((a, a + b))
        if h == a:
            moves.append((a, b))
            break
        a, b = sorted((a, h))
    yield from reversed(moves)


def borrow(tree, c, s, d, root_side):
    """Lower d to s and restore every other earlier spoke."""
    if s + d in root_side:
        yield from double_star(c, s)
    yield s, s + d
    if s + d not in root_side:
        return
    if 2 * s != c:
        yield 0, c - s
    y = max(set(range(c, len(tree) + 1)) - root_side)
    yield y, y + s


def check_leaves(tree, stats):
    c = next(i for i, p in enumerate(tree, 1) if p)
    adj = graph(tree, None)
    h = next((i for i in range(1, c) if len(adj[i]) > 1), c)
    if h < c:
        moves = branch(tree, h)
        assert all(x == 0 or x >= h for x, y in moves)
        stats["branch"] += 1
        return
    d, root_side = first_split(adj, c, 0)
    assert d >= c and tree[d - 1] == c
    for s in range(1, c):
        steps = list(perform(tree, borrow(tree, c, s, d, root_side)))
        end = steps[-1]
        assert len(steps) <= 3 * (c - 1)
        assert end[d - 1] == s and end[::-1] < tree[::-1]
        assert all(end[i - 1] == tree[i - 1]
                   for i in range(1, len(tree) + 1) if i not in {s, d})
        assert all(len(v) == 1 for i, v in enumerate(graph(end, None))
                   if 0 < i < c and i != s)
        if s + d not in root_side:
            stats["direct"] += 1
        elif 2 * s == c:
            stats["half"] += 1
        else:
            stats["pair"] += 1


def path(tree, stats):
    c = next(i for i, p in enumerate(tree, 1) if p)
    assert c > 1
    adj = graph(tree, None)
    m = next((i for i in range(1, c) if len(adj[i]) > 1), None)
    if m is not None:
        steps = branch(tree, m)
        stats["at m" if steps[-1][0] else "at 0"] += 1
        yield steps, 2
        return

    k, side = first_split(adj, c, 0)
    assert k >= c and tree[k - 1] == c
    stats["chain"] += 1
    for q in range(2, c + 1):
        if c % q:
            continue
        s = c // q
        steps = list(chain(c, q)) if s + k in side else []
        steps.append((s, s + k))
        yield steps, q.bit_length() - 1 + q.bit_count()


def run(n):
    count = paths = longest = 0
    stats = Counter()
    for tree in trees(n + 1):
        if tree[0] or not any(tree):
            continue
        count += 1
        check_leaves(tree, stats)
        for moves, bound in path(tree, stats):
            paths += 1
            d = moves[-1][1] - moves[-1][0]
            assert all(y - x < d for x, y in moves[:-1])
            steps = list(perform(tree, moves))
            assert 1 <= len(steps) <= bound <= 2 * n.bit_length() - 1
            assert steps[-1][::-1] < tree[::-1]
            longest = max(longest, len(steps))
    print(f"N={n} starts={count} paths={paths} longest={longest}",
          dict(stats), flush=True)


def example():
    start = tuple(map(int, "00603000500000"))
    found = {start}
    for _ in range(2):
        for tree in list(found):
            for d in range(1, len(tree)):
                side = component(graph(tree, d), 0)
                for x in range(len(tree) + 1 - d):
                    if (x in side) != (x + d in side):
                        found.add((*tree[:d - 1], x, *tree[d:]))
    assert len(found) == 47 and min(t[::-1] for t in found) == start[::-1]
    ends = list(perform(start, [(1, 2), (1, 3), (1, 6)]))
    assert len(ends) == 3 and ends[-1][::-1] < start[::-1]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=10)
    example()
    for order in range(2, parser.parse_args().max_n + 1):
        run(order)
