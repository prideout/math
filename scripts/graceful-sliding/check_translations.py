# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check explicit prefix slides used in the square root bound.

For each slide make a full completion and independently check both
trees. Between prefix slides we can choose the shorter edges afresh
in the proof. We do not assert connectivity within a prefix.
"""

from itertools import pairwise

from check_arms import parts


def prefix(n, m, special, isolate):
    """Displace a few spokes to make specified paths and singletons."""
    p = dict.fromkeys(range(m, n + 1), 0)
    assert special.keys() <= p.keys()
    p.update(special)
    blocked = {x for d, i in special.items() for x in (i, i + d)}
    blocked.update(isolate)
    for d in isolate:
        assert m <= d <= n and not p[d]
        i = next(x for x in range(1, m)
                 if x not in blocked and x + d not in blocked
                 and x + d <= n and not p[x + d])
        blocked.update((i, i + d))
        p[d] = i
    parts(n, p)
    return p


def slide(n, m, p, d, new, short):
    """Build one tree supporting the slide and check the resulting tree."""
    assert p[d] != new
    tree = p.copy()
    for x, y in short:
        length = abs(y - x)
        assert 1 <= length < m and length not in tree
        tree[length] = min(x, y)
    c = parts(n, tree)
    for length in range(m - 1, 0, -1):
        if length not in tree:
            tree[length] = next(i for i in range(n + 1 - length)
                                if c.link(i, i + length))
    assert len(tree) == n
    parts(n, tree)
    tree[d] = new
    parts(n, tree)
    p[d] = new


def two_translations(side):
    n, m = 320, 64
    u, v, r, z = 40, 41, 32, 24
    d, k = 110, 190
    # Repeated u,v. The translates at r,z both initially close cycles.
    special = {
        d: u, d - 1: v,
        k: r, k - d: r + d,
        200: z, 200 - d: z + d,
    }
    s = z + k
    isolate = [u + d, r + d, z + d, r + k, z + 200]
    if side is not None:
        special[s - side] = side
        isolate.append(s)
    p = prefix(n, m, special, isolate)
    c = parts(n, p)
    assert c.root(u) == c.root(v)
    assert c.root(r) == c.root(r + d)
    assert c.root(z) == c.root(z + d)
    assert len({c.root(i) for i in (u, r, z)}) == 3
    if side == r:
        short = [(z + d, r + d)]
    elif side == r + d:
        short = [(z, r)]
    else:
        short = [(s, r + k), (z, 50), (50, r)]
    slide(n, m, p, k, z, short)
    c = parts(n, p)
    assert c.root(r) != c.root(r + d)
    assert c.root(u) == c.root(v)
    slide(n, m, p, d, r, [(r + d, u + d), (r, 51), (51, u)])
    c = parts(n, p)
    assert c.root(u) != c.root(v)


def sweep():
    m = 65536
    n = 5 * m
    assert m * m >= 10000 * (n + 1)
    u, v, y = 2 * m, 2 * m + 1, 100
    h = u - y
    r = u - m // 8
    s = r + h
    # Here the old edge goes left and the new edge goes right.
    path = [s]
    used = {u - r, v - r}
    while path[-1] - u >= m:
        step = next(i for i in range(m // 2, 3 * m // 4 + 1)
                    if i not in used)
        used.add(step)
        path.append(path[-1] - step)
    last = path[-1]
    mid = next(i for i in range(u + 2, last)
               if len(used | {last - i, i - u}) == len(used) + 2)
    path.extend([mid, u])
    p = prefix(n, m, {h: y, h + 1: y}, [r, v, *path])
    c = parts(n, p)
    assert c.root(u) == c.root(v)
    assert len({c.root(i) for i in [r, *path]}) == len(path) + 1
    window = range(u, u + m // 4)
    before = len({c.root(i) for i in window})
    assert before < m // 8
    short = [*pairwise(path), (r, v)]
    slide(n, m, p, h, r, short)
    c = parts(n, p)
    assert len({c.root(i) for i in window}) == before + 1
    print(f"Sweep on {n + 1} labels, {len(short)} short edges prescribed")


if __name__ == "__main__":
    for endpoint in (32, 142, None):
        two_translations(endpoint)
    print("Both translations checked in all three cases")
    sweep()
