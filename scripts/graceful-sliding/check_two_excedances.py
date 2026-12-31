# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check the two-excedance family and its forced path and escape."""


def chain(p, c):
    assert c == sorted(set(c)) and not set(p).intersection(c)
    for i, j in zip(c, c[-1:] + c[:-1]):
        p[i] = j


def tree(n, p, arcs):
    assert sorted(p.values()) == list(range(1, n))
    assert p.keys() == arcs.keys()
    children = [[] for _ in range(n + 1)]
    for x, y in arcs.items():
        assert 0 <= y <= n and abs(x - y) == p[x]
        children[y].append(x)
    queue = [0, n]
    for v in queue:
        queue.extend(children[v])
    assert len(queue) == n + 1
    return queue


def check(l):
    assert l >= 4 and l & (l - 1) == 0
    r = 8 * l
    d = r * l - 2 * l
    y = [d + 1] + [1 + r * j for j in range(l + 1, 2 * l)]
    n = y[-1] + 2
    t = n // 2
    v = [1 + j // (j & -j) for j in range(l + 1, 2 * l)] + [2]
    assert sorted(v) == list(range(2, 2 * l + 1, 2))

    p = {}
    chain(p, [1, *range(3, t + 1), d])
    chain(p, [2, *(z for x, a in zip(y, v) for z in (x - a, x))])
    for i in range(1, n):
        p.setdefault(i, i)
    assert {i for i in p if p[i] > i} == {1, 2}

    # Follow every possible parent choice at each new label on the
    # path from 1. A return to any earlier label is impossible.
    parent = {i: i - k for i, k in p.items()}
    x = 1
    earlier = set()
    while x not in (0, n):
        earlier.add(x)
        options = [z for z in (x - p[x], x + p[x])
                   if 0 <= z <= n and z not in earlier]
        assert len(options) == 1
        parent[x] = options[0]
        x = parent[x]
    assert x == n and set(y + v) <= earlier
    tree(n, p, parent)
    possible = {i + k for i, k in p.items()}
    for a in range(6, 2 * l + 1, 2):
        assert a in earlier and parent[a] > a
        assert a not in possible

    # Change just one edge and check its new token assignment.
    z = y[0] - v[0]
    assert p[z + 1] == z + 1
    before = {p[x]: min(x, u) for x, u in parent.items()}
    parent[1], parent[y[0]] = z + 1, 1
    p[1], p[y[0]] = p[y[0]], p[1]
    tree(n, p, parent)
    after = {p[x]: min(x, u) for x, u in parent.items()}
    assert {k for k in before if before[k] != after[k]} == {z}

    # Use target order. Check that when an edge is changed the path
    # from its new parent to an extreme is already in place.
    target = {i: (i - k if i >= k else i + k) for i, k in p.items()}
    order = tree(n, p, target)
    seen = {0, n}
    count = 1
    for x in order[2:]:
        assert target[x] in seen
        if parent[x] != target[x]:
            parent[x] = target[x]
            count += 1
        seen.add(x)
    assert len({max(i, u) for i, u in parent.items()} | {n}) >= n - 2
    return n, len(earlier), l - 2, count


if __name__ == "__main__":
    print("N forced guaranteed_minima slides")
    for i in range(2, 8):
        print(*check(1 << i))
