# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check projected insertions in the local minima theorem.

The small examples test the projection and its residue condition. The
last family checks actual lifts with the omitted length larger than one,
including attachments carrying subtrees outside the local interval.
"""

from collections import Counter, deque
from random import Random

from check_small import find, is_forest


def join(groups, x, y):
    a = find(groups, x)
    b = find(groups, y)
    if a == b:
        return False
    groups[b] = a
    return True


def partition(n, positions, fixed):
    groups = list(range(n + 1))
    for d in fixed:
        x = positions[d]
        assert join(groups, x, x + d)
    return groups


def verify(n, positions):
    assert len(positions) == n
    assert all(0 <= x <= n - d for d, x in positions.items())
    assert is_forest(n + 1, ((x, x + d) for d, x in positions.items()))


def transplant(positions, m, labels):
    """Let each listed label keep its path to 0 via larger labels.

    Each triple (j, x, shift) starts with length j pointing to 0 or 1
    from x. If shift is true, move this edge outside the interval.
    """
    for a, (j, x, shift) in enumerate(labels):
        d = m + 1 + 2 * a * (m // 10)
        e = d + x
        assert positions[d] == positions[e] == positions[d + e] == 0
        positions[d] = x
        positions[e] = d
        if shift:
            assert positions[j] + j == x
            assert positions[e + j] == 0
            positions[j] = e


def prepare(m, n, pos):
    upper = {}
    for d, x in pos.items():
        if x + d <= m:
            upper.setdefault(x + d, d)
    r = m - len(upper)
    free = set(upper.values())
    q = min(free)
    assert q <= r + 1
    fixed = set(pos) - free
    groups = partition(n, pos, fixed)
    for x in range(m + 1 - q):
        join(groups, x, x + q)
    for d in sorted(free - {q}, reverse=True):
        x = pos[d]
        if join(groups, x, x + d):
            fixed.add(d)
    assert len({find(groups, x) for x in range(n + 1)}) == 1
    assert len(fixed) <= n - m + 2 * r
    return fixed, q, r


def paths(n, pos, fixed):
    """Return component and path masks for the projected forest."""
    adj = [[] for _ in range(n + 1)]
    for d, x in pos.items():
        mask = 0 if d in fixed else 1 << d
        adj[x].append((x + d, mask))
        adj[x + d].append((x, mask))
    parts = [-1] * (n + 1)
    path = [0] * (n + 1)
    for v in range(n + 1):
        if parts[v] >= 0:
            continue
        parts[v] = v
        todo = [v]
        for x in todo:
            for y, bit in adj[x]:
                if parts[y] < 0:
                    parts[y] = v
                    path[y] = path[x] ^ bit
                    todo.append(y)
    return parts, path


def install(n, pos, fixed, i):
    """Insertion of 0i. Record each exchange for an independent replay."""
    if not pos[i]:
        return []
    parts, path = paths(n, pos, fixed)
    initial = path[i]
    moves = []
    if not parts[i] and not initial & (1 << i):
        prev = {}
        todo = deque()

        def offer(z, step):
            while z:
                bit = z & -z
                d = bit.bit_length() - 1
                if d not in prev:
                    prev[d] = step
                    todo.append(d)
                z ^= bit

        offer(initial, None)
        while todo:
            d = todo.popleft()
            for x in range(n - d + 1):
                if parts[x] != parts[x + d]:
                    moves.append((d, x))
                    while prev[d] is not None:
                        d, x = prev[d]
                        moves.append((d, x))
                    break
                offer(path[x] ^ path[x + d], (d, x))
            if moves:
                break
        assert moves
    moves.append((i, 0))
    return moves


def check(m, n, pos, t, rng, stats):
    verify(n, pos)
    fixed, q, r = prepare(m, n, pos)
    h = min(m, n + 1 - m)
    assert h >= 24 * (len(fixed) - n + m + t)
    stats["trees"] += 1
    stats["omitted above one"] += q > 1
    del pos[q]
    groups = partition(n, pos, fixed)
    order = list(range(1, t + 1))
    rng.shuffle(order)
    for i in order:
        if i == q or i in fixed or not join(groups, 0, i):
            continue
        moves = install(n, pos, fixed, i)
        stats["longest"] = max(stats["longest"], len(moves))
        stats["target used earlier"] += any(d == i for d, _ in moves[:-1])
        for d, x in moves:
            assert d not in fixed and d != q and pos[d] != x
            pos[d] = x
            comp = partition(n, pos, pos)
            assert any(find(comp, y) != find(comp, y + q)
                       for y in range(m + 1 - q))
            stats["exchanges"] += 1
        assert pos[i] == 0
        fixed.add(i)
    assert sum(pos.get(i) != 0 for i in range(1, t + 1)) <= 4 * r + 1

def ascending_slots(m, n, missing, rng):
    """Use a decreasing chain of tokens, with its only rise at slot 1."""
    pos = dict.fromkeys(range(1, n + 1), 0)
    labels = [1, *range(2, missing + 2)]
    labels.extend(x for x in range(missing + 2, m) if rng.randrange(3))
    labels.append(m)
    pos[m] = 1
    for i, j in zip(labels, labels[1:]):
        pos[i] = j - i
    transplant(pos, m, [(j, j + 1, True) for j in range(1, missing + 1)])
    return pos


def lock(q, stats):
    """Send the ends of a q-pair to two singleton targets."""
    m, n = 256, 1152
    p = 40
    v, w = 3 * p, 3 * (p + q)
    d = v
    pos = dict.fromkeys(range(1, n + 1), 0)
    pos[w] = q
    pos[q] = v
    pos[d] = w
    # Each chosen tip also carries a label above the interval.
    transfer = [(j, j, True) for j in range(1, q)]
    transplant(pos, m, transfer + [(p, p, False), (p + q, p + q, False)])
    verify(n, pos)
    _, omitted, _ = prepare(m, n, pos)
    assert omitted == q
    groups = partition(n, pos, set(pos) - {q, d})
    assert len({find(groups, x) for x in (0, v, w)}) == 3
    assert all(find(groups, x) == find(groups, 0)
               for x in range(n + 1) if x not in (v, w))
    goal = {**pos, d: 0, q: w}
    # Neither change can be made first.
    for i in (q, d):
        alt = {**pos, i: goal[i]}
        assert not is_forest(n + 1, ((x, x + k) for k, x in alt.items()))
    moves = [(k, x) for x in (p, p + q) for k in (x, 2 * x)]
    route = moves + [(q, p), (d, 0), (q, w)]
    route.extend((k, 0) for k, _ in reversed(moves))
    for k, x in route:
        assert pos[k] != x
        pos[k] = x
        verify(n, pos)
        stats["slides"] += 1
    assert pos == goal


def repeat_target(stats):
    """The shortest search may use the target length before installing it."""
    m, n = 400, 512
    pos = dict.fromkeys(range(1, n + 1), 0)
    pos.update({1: 199, 2: 396, 200: 1, 398: 2})
    verify(n, pos)
    del pos[1]
    fixed = set(range(m + 1, n + 1))
    moves = install(n, pos, fixed, 2)
    assert moves == [(2, 198), (398, 0), (2, 0)]
    for d, x in moves:
        pos[d] = x
        partition(n, pos, pos)
    stats["longest"] = max(stats["longest"], len(moves))
    stats["target used earlier"] += 1
    stats["exchanges"] += len(moves)


def main():
    rng = Random(4077)
    stats = Counter()
    m, n, t = 480, 2048, 12
    for k in range(5):
        for _ in range(8):
            check(m, n, ascending_slots(m, n, k, rng), t, rng, stats)
    repeat_target(stats)
    for q in range(1, 6):
        lock(q, stats)
    print(dict(stats))


if __name__ == "__main__":
    main()
