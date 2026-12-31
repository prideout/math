# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check signed translation balance on trees and alternating moves.

The whole-tree test enumerates every graceful tree through N. The
branch test uses all rooted trees on up to a specified number of
vertices. Each chain of consecutive labels is specified by its size.
We also test the asymmetric boundary with root x and missing label 0.
"""

import argparse
from collections import Counter, deque
from itertools import combinations

from check_boxes import tree_sign
from check_translates import trees


def graceful(n):
    def extend(d, blocks, used):
        if d == 0:
            yield tuple(reversed(used))
            return
        for x in range(n + 1 - d):
            i, j = blocks[x], blocks[x + d]
            if i != j:
                nxt = [i if y == j else y for y in blocks]
                yield from extend(d - 1, nxt, used + [x])

    yield from extend(n, list(range(n + 1)), [])


def cut(edges, start, drop):
    part = {start}
    queue = [start]
    for x in queue:
        for u, v in edges:
            if (u, v) != drop and x in (u, v):
                y = x ^ u ^ v
                if y not in part:
                    part.add(y)
                    queue.append(y)
    return part


def boundary(p, delta):
    n = len(p)
    end = n if delta > 0 else 0
    edges = tuple((x, x + d) for d, x in enumerate(p, 1))
    total = 0
    for e in edges:
        if end in e:
            u = e[0] ^ e[1] ^ end
            total += u + delta in cut(edges, u, e)
    return total


def farthest(graph, source):
    if not graph:
        return 0
    dist = dict.fromkeys(source, 0)
    queue = deque(source)
    while queue:
        v = queue.popleft()
        for u in graph[v]:
            if u not in dist:
                dist[u] = dist[v] + 1
                queue.append(u)
    assert len(dist) == len(graph)
    return max(dist.values())


def full(n, count):
    signs = {p: tree_sign(p) for p in graceful(n)}
    graph = {}
    for p, sign in signs.items():
        assert sign
        for i in range(n - 1):
            q = p[:i] + (p[i] + 1,) + p[i + 1:]
            if q in signs:
                graph.setdefault((p, 1), []).append((q, -1))
                graph.setdefault((q, -1), []).append((p, 1))
    assert {p for p, d in graph} == set(signs)
    count["trees"] += len(signs)
    count["moves"] += sum(map(len, graph.values())) // 2
    directed = {t: [] for t in graph}
    reverse = {t: [] for t in graph}
    live = set(graph)
    terminal = {1: [], -1: []}
    while live:
        todo = [live.pop()]
        boundary_sum = Counter()
        for v in todo:
            p, d = v
            value = boundary(p, d)
            assert value == -signs[p] * sum(signs[q] for q, _ in graph[v])
            if value:
                terminal[d].append(v)
            boundary_sum[d] += value
            for y in graph[v]:
                q, _ = y
                if signs[p] * signs[q] * d < 0:
                    assert p[0] <= q[0]
                    directed[v].append(y)
                    reverse[y].append(v)
                if y in live:
                    live.remove(y)
                    todo.append(y)
        assert boundary_sum[1] == boundary_sum[-1] > 0
        count["bands"] += 1
    for starts in terminal.values():
        count["max"] = max(count["max"], farthest(graph, starts))
    a = farthest(directed, terminal[1])
    b = farthest(reverse, terminal[-1])
    count["directed_max"] = max(count["directed_max"], a, b)


def blocks(n, low=1):
    if not n:
        yield ()
    for k in range(low, n + 1):
        for p in blocks(n - k, k):
            yield (k,) + p


def slot(t):
    return tuple(sorted(tuple(sorted(e)) for e in t))


def translated(t, v, step):
    """An internal neighbor, or None for a valid exit, per usable edge."""
    for i, e in enumerate(t):
        f = (step(e[0]), step(e[1]))
        if None in f:
            continue
        part = v - cut(t, 0, e)
        if (f[0] in part) != (f[1] in part):
            if not set(f) <= v:
                yield None
            else:
                yield slot(t[:i] + (f,) + t[i + 1:])


def branch(n, count):
    # Isolated root 0. Each chain has two external images, represented
    # by -1. Only the positions relative to the chains matter.
    v = set(range(n))
    all_trees = [slot(t) for t in trees(n)]
    for sizes in blocks(n - 1):
        end = {0}
        x = 0
        for k in sizes:
            x += k
            end.add(x)

        def plus(y):
            return -1 if y in end else y + 1

        def minus(y):
            return -1 if y - 1 in end or y == 0 else y - 1

        graph = {}
        source = []
        for t in all_trees:
            for d, step in ((1, plus), (-1, minus)):
                adj = list(translated(t, v, step))
                if adj:
                    graph[t, d] = [(u, -d) for u in adj if u]
                    if None in adj:
                        source.append((t, d))
        count["rooted"] += len(all_trees)
        count["exits"] += len(source)
        count["indirect"] += len(graph) - len(source)
        count["max"] = max(count["max"], farthest(graph, source))


def asymmetric(n, count):
    # In label order use root x, leftmost label 1 and any other
    # labels from 2 through x-3, always including x-2.
    for x in range(5, n + 1):
        for size in range(3, min(6, x - 1) + 1):
            for w in combinations(range(2, x - 2), size - 3):
                b = (x, 1, x - 2) + w
                v = set(range(size))

                def plus(y):
                    return b.index(b[y] + 2) if b[y] + 2 in b else -1

                def minus(y):
                    if y == 1:
                        return None
                    return b.index(b[y] - 2) if b[y] - 2 in b else -1

                seen = set()
                for t in trees(size):
                    t = slot(t)
                    if t in seen:
                        continue
                    good = True
                    todo = [t]
                    seen.add(t)
                    for u in todo:
                        for step in (plus, minus):
                            for other in translated(u, v, step):
                                if other is None:
                                    good = False
                                elif other not in seen:
                                    seen.add(other)
                                    todo.append(other)
                    if good:
                        count["sealed"] += len(todo)
                        count["movable"] += len(todo) if len(todo) > 1 else 0
                        for u in todo:
                            check_parent(b, u)


def check_parent(b, t):
    for e in t:
        if 1 not in e:
            continue
        y = b[e[0] ^ e[1] ^ 1] - 2
        part = set(b[i] for i in cut(t, 0, e))
        if 1 not in part:
            assert y in b and y not in part
        else:
            assert y in part or y not in b


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=9)
    parser.add_argument("--branches", type=int, default=6)
    opts = parser.parse_args()
    a, b, c = Counter(), Counter(), Counter()
    for n in range(2, opts.max_n + 1):
        full(n, a)
    for n in range(2, opts.branches + 1):
        branch(n, b)
    asymmetric(opts.max_n, c)
    print(dict(a), dict(b), dict(c))
