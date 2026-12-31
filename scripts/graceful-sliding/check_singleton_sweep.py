# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Test the interval theorem on every forest with a central unit leaf.

If a conclusion fails, find an actual way to grow the unit cut. Only try
slides whose old or new edge meets the proposed interval. At n = 12 also
test this restriction on forests passing all conditions and allow outside
slides in a second search. Try both unit neighbors at every search node.
"""

import argparse
from collections import Counter, deque


def forests(n):
    """Lower endpoints from length 2 on, leaving floor(n/2) isolated."""
    middle = n // 2

    def visit(d, part):
        if d == 1:
            yield ()
            return
        for p in range(n - d + 1):
            if p == middle or p + d == middle:
                continue
            a, b = part[p], part[p + d]
            if a != b:
                for rest in visit(d - 1, part.replace(bytes([a]), bytes([b]))):
                    yield (*rest, p)

    yield from visit(n, bytes(range(n + 1)))


def interval(p):
    n = len(p) + 1
    c = n // 2
    a = max(x for d, x in enumerate(p, 2) if x < c and x + d == n)
    b = min(d for d, x in enumerate(p, 2) if x == 0 and d > n - c)
    return range(a + 1, b)


def neighbors(x, d, n):
    return [y for y in (x - d, x + d) if 0 <= y <= n]


def reachable(adj, start, avoid=-1):
    seen = {start}
    todo = [start]
    while todo:
        for y in adj[todo.pop()]:
            if y != avoid and y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


def classify(p, inside):
    """Check the outside tree, the list, and the cut and path conditions."""
    n = len(p) + 1
    left, right = inside[0], inside[-1]
    slot = {}
    outside = {}
    adj = [[] for _ in range(n + 1)]
    for d, x in enumerate(p, 2):
        y = x + d
        if x in inside and y in inside:
            return "internal"
        if x in inside or y in inside:
            z = x if x in inside else y
            i = z - (z > n // 2)
            if i in slot:
                return "branch"
            slot[i] = d
        else:
            adj[x].append(y)
            adj[y].append(x)
            outside[d] = x
    assert len(slot) == len(inside) - 1
    assert len(reachable(adj, 0)) + len(inside) == n + 1

    requests = {}
    for i, t in slot.items():
        bound = min(max(j, n - j) for j in (i, i + 1))
        if not max(i + 1 - left, right - i) < t <= bound:
            return "distance"
        for j in (i, i + 1):
            for v in neighbors(j, t, n):
                assert v not in inside
                requests[v] = max(requests.get(v, 0), bound)

    for d, x in outside.items():
        side = reachable(adj, x, x + d)
        root = 0 in side
        if any((v in side) != root for v, bound in requests.items()
               if d <= bound):
            return "path"
        if any((v in side) != root for j in inside
               for v in neighbors(j, d, n) if v not in inside):
            return "cut"

    assert 2 in outside
    return "passes"


def moves(p, leaf, inside):
    """One nonunit slide, possibly preceded by a change of unit neighbor."""
    n = len(p) + 1
    adj = [[] for _ in range(n + 1)]
    for d, x in enumerate(p, 2):
        adj[x].append(x + d)
        adj[x + d].append(x)
    for d, x in enumerate(p, 2):
        side = reachable(adj, x, x + d)
        for anchor in (leaf - 1, leaf + 1):
            for z in neighbors(leaf, d, n):
                if (anchor in side) == (z in side):
                    continue
                size = len(side) if anchor in side else n - len(side)
                if size > 1:
                    yield None
                    return
                y = min(leaf, z)
                yield p[:d - 2] + (y,) + p[d - 1:], anchor

    for d, x in enumerate(p, 2):
        side = reachable(adj, x, x + d)
        for y in range(n - d + 1):
            if y == x or leaf in (y, y + d):
                continue
            if inside and all(j not in inside for j in (x, x + d, y, y + d)):
                continue
            if (y in side) != (y + d in side):
                yield p[:d - 2] + (y,) + p[d - 1:], leaf


def escape(p, inside):
    start = p, (len(p) + 1) // 2
    seen = {start}
    queue = deque([(start, 0)])
    while queue:
        state, depth = queue.popleft()
        for step in moves(*state, inside):
            if step is None:
                return depth + 1
            if step not in seen and (not inside or step[1] in inside):
                seen.add(step)
                queue.append((step, depth + 1))
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=11)
    args = parser.parse_args()
    for n in range(8, args.max_n + 1):
        tests = Counter()
        lengths = Counter()
        passed = Counter()
        for p in forests(n):
            inside = interval(p)
            case = classify(p, inside)
            tests[case] += 1
            if case != "passes":
                steps = escape(p, inside)
                assert steps, (p, inside)
                lengths[steps] += 1
            elif n == 12:
                assert not escape(p, inside)
                steps = escape(p, None)
                assert steps
                passed[steps] += 1
        print(n, tests.total(), dict(tests), dict(sorted(lengths.items())),
              dict(sorted(passed.items())), flush=True)


if __name__ == "__main__":
    main()
