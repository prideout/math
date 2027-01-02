#!/usr/bin/env -S uv run --no-project
"""Construct and audit the diameter-five labelings with a mixed center."""

from collections import Counter
from itertools import product
from pathlib import Path

from check_slot_residues import append, check, cuts_for_pairs
from check_slot_terminal import terminal


# A prefix consumes every position before q. At and after q the
# remaining counts must be positive. The first two prefixes are empty.
# q, high, low, pair cuts
ROWS = [
    (0, [], [], []),
    (-1, [], [], []),
    (0, [], [], [(-1, 0, 0)]),
    (1, [-3, 0, 4], [0], [(0, 0, 0), (-3, 0, 1)]),
    (1, [0, 0, 1], [3, -2], [(0, 0, 0), (-2, 2, 1)]),
    (1, [-2, 2], [0], [(0, 0, 0)]),
    (2, [0, -2, 1, 0, 3], [1, -2],
     [(0, 0, 0), (1, 1, 0), (-2, 1, 1)]),
    (3, [-3, 2, 2, 1, 4], [0], [(0, 0, 0), (-3, 0, 1),
                                (2, 1, 1), (1, 3, 1)]),
    (2, [0, 0, 3], [], [(0, 0, 0), (1, 1, 0)]),
    (3, [0, 1, -2, 3, 4], [1, 2],
     [(0, 0, 0), (1, 1, 0), (-2, 1, 1), (2, 5, 1)]),
    (0, [-2, 1], [-1], [(-1, 0, 0), (-2, 0, 1)]),
    (0, [-2, -1], [-1, -2], [(-1, 0, 0), (-2, 0, 1)]),
    (2, [0, -3, -3, 4, 5], [0, 1, 1],
     [(0, 0, 0), (-3, 0, 1), (1, 5, 1)]),
    (2, [0, -2, 1, 5], [1], [(0, 0, 0), (1, 1, 0), (-2, 1, 1)]),
    (2, [0, -3, 2, 3], [0, 1],
     [(0, 0, 0), (-3, 0, 1), (1, 4, 1)]),
    (0, [-1, 0], [2, -3], [(-1, 0, 0), (-3, 1, 1)]),
    (2, [-2, 1, 0, 3], [-1],
     [(-1, 0, 0), (0, 0, 0), (-2, 0, 1), (1, 1, 1)]),
]


# A layout is given by c, x, y, start end, and possibly an early
# leaf. Y1 at Y2 forces H1 to be at A. H1 at H2 forces Y1 to be at B.
LAYOUTS = [
    (0, 1, 0, 1, ''), (0, 0, 1, 0, ''), (0, 0, 0, 0, ''),
    (1, 1, 0, 1, ''), (1, 1, 0, 0, ''), (1, 0, 0, 0, ''),
    (0, 0, 2, 0, ''), (0, 2, 0, 1, ''),
    (0, 2, 0, 0, 'Y'), (0, 1, 0, 0, 'Y'),
    (0, 3, 0, 1, 'Y'), (0, 0, 3, 0, 'H'),
]


def audit(row):
    q, high, low, cuts = row
    w = len(high)-len(low)
    check((high, low), w, Counter(high+low))
    js = {j for j, a, t in cuts}
    cuts_for_pairs(high, low, cuts, js, len(high))
    if q is not None:
        assert q in (w, w-1) and all(j < q for j in js)


def index(name, x, y, t):
    i = int(name[1:])
    return 2*(i-y)-t if name[0] == 'H' else 2*(i-x)+t-1


def layout(n, spec):
    c, x, y, t, early = spec
    size = n-c-x-y+bool(early)
    if size < 0 or size % 2:
        return
    k = size//2
    if early and k < 2:
        return
    fixed = {'H-1': 'A'} if c else {}
    if early:
        if early == 'Y':
            fixed.update(Y1='Y2', H1='A')
        else:
            fixed.update(H1='H2', Y1='B')
    for i in range(1, x+1):
        fixed[f'Y{k+i}'] = 'B'
    for i in range(1, y+1):
        fixed[f'H{k+i}'] = 'A'
    groups = [(owner, (name,)) for name, owner in fixed.items()
              if owner in ('A', 'B')]
    groups.extend(('', (f'H{i}', f'Y{i}'))
                  for i in range(1+bool(early), k+1))
    assert sum(len(g) for _, g in groups) == n
    return fixed, groups, k


def signed(counts, first):
    """Counts start at 0 or -1. The first high row is forced."""
    if not counts:
        return [], []
    if first == 0:
        return terminal(counts)
    assert first == -1
    high, low = terminal([counts[0]+1]+counts[1:])
    assert high[0] == 0
    return [j-1 for j in high[1:]], [j-1 for j in low]


def finish(row, demand):
    q, high, low, cuts = row
    high, low = high[:], low[:]
    remaining = demand.copy()
    remaining.subtract(high+low)
    for j, a, t in reversed(cuts):
        r = remaining.pop(j)
        assert r >= 0 and r % 2 == 0
        high[a:a] = [j]*(r//2)
        low[t:t] = [j]*(r//2)
    assert all(v >= 0 for v in remaining.values())
    remaining = +remaining
    if remaining:
        w = len(high)-len(low)
        assert set(remaining) == set(range(q, max(remaining)+1))
        tail = [remaining[i] for i in sorted(remaining)]
        append((high, low), *signed(tail, q-w))
    return check((high, low), len(high)-len(low), +demand)


def verify(c, p, t, edges, counts, row):
    """Build the actual tree from an endpoint layout and leaf counts."""
    # H0 and Y0 are the centers. Counts exclude all early leaves.
    r = sum(z.startswith('Y') for z in edges)
    m = 1+len(edges)+sum(counts.values())
    M = m-c
    x, y = r-p, len(edges)-c-p-r
    lab = dict(A=0, B=M)
    for z in edges:
        i = int(z[1:])
        lab[z] = i if z[0] == 'Y' else M-i
    lengths = [M]+[abs(lab[z]-lab[v]) for z, v in edges.items()]
    n = sum(counts.values())
    assert sorted(lab.values()) == list(range(r+1))+list(range(r+n+1, m+1))
    assert sorted(lengths) == list(range(1, p+1))+list(range(p+n+1, m+1))
    parents = {index('H0' if z == 'B' else z, x, y, t): z for z in counts}
    assert len(parents) == len(counts)
    demand = Counter({j: counts[z] for j, z in parents.items()})
    high, low = finish(row, demand)
    for a, j in enumerate(high):
        z = 2*a-j
        label = r+1+z//2 if z % 2 == t else r+n-z//2
        assert abs(label-lab[parents[j]]) == p+n-a
        lengths.append(p+n-a)
        lab[('high', a)] = label
    for a, j in enumerate(low):
        z = 2*a+1+j
        label = r+1+z//2 if z % 2 == t else r+n-z//2
        assert abs(label-lab[parents[j]]) == p+1+a
        lengths.append(p+1+a)
        lab[('low', a)] = label
    assert sorted(lab.values()) == list(range(m+1))
    assert sorted(lengths) == list(range(1, m+1))


def residues(n, s, flags, spec, row, grow):
    """Keep one assignment for each four-tuple and parity."""
    parts = layout(n, spec)
    if parts is None:
        return
    fixed, groups, k = parts
    c, x, y, t, early = spec
    q, high, low, cuts = row
    w = len(high)-len(low)
    use = Counter(high+low)
    if early:
        use[index(early+'2', x, y, t)] += 1
    free = {j for j, a, b in cuts}
    place = {z: index(z, x, y, t) for _, g in groups for z in g}
    if s:
        place['B'] = index('H0', x, y, t)
    J = set(place.values())
    if (not J.issuperset(use) or not J.issuperset(free)
            or not J.issuperset(range(q, max(J)+1))):
        return
    # At most one request for an arm of size exactly one.
    exact = {j for j in J if j < q and j not in free}
    if len(exact) > 1 or any(use[j] != 1 for j in exact):
        return
    if grow:
        # Two new pairs before the final unpaired arms. Every
        # position with a prescription must stay in the fixed part.
        first = min(index(f'{z}{k+1}', x, y, t) for z in 'HY')
        if first < q or any(j >= first for j in set(use) | free):
            return

    def valid(j, m, unit):
        if j >= q:
            return m > use[j]
        if j in exact:
            return m == 1 and unit
        return m >= use[j] and (m-use[j]) % 2 == 0

    if s and not valid(place['B'], s, False):
        return
    # Track the two possible colorings simultaneously.
    def bit(j, m):
        d = j-w
        return ((d//2 % 2)+2*((d+1)//2 % 2))*((m-use[j]) % 2)

    start = bit(place['B'], s) if s else 0
    states = {(0, 0, 0, 0, start): ()}
    for who, g in groups:
        options = []
        for a in (0, 1):
            name = 'AB'[a]
            if who and name != who:
                continue
            for par in product((0, 1), repeat=len(g)):
                cc = [0]*4
                block = []
                digit = 0
                for v, b in zip(g, par):
                    m = 2 if b else (1 if flags[a] else 3)
                    j = place[v]
                    if not valid(j, m, not s and flags[a]):
                        break
                    cc[2*a+b] += 1
                    digit ^= bit(j, m)
                    block.append((v, name, m, j in exact))
                else:
                    options.append((*cc, digit, tuple(block)))
        if not options:
            return
        states = {(i+u, j+v, h+l, f+g2, r ^ bit0): path+block
                  for u, v, l, g2, bit0, block in options
                  for (i, j, h, f, r), path in states.items()}
    for (u, v, l, b, r), path in states.items():
        parity = (u+l+s-sum(use.values())) % 2
        if not (r >> parity & 1):
            yield (u, v, l, b), path


def inspect(n, s, spec, row, path, expand):
    fixed, _, k = layout(n, spec)
    c, x, y, t, early = spec
    counts = {'B': s+2*expand} if s else {}
    for i, (name, side, m, exact) in enumerate(path):
        assert name not in fixed or fixed[name] == side
        fixed[name] = side
        counts[name] = m if exact else m+2*(1+i % 3)*expand
    if early:
        counts[early+'2'] -= 1
    verify(c, k, t, fixed, counts, row)


def extend_layout(n, spec, path, side, m):
    _, _, k = layout(n, spec)
    final = {f'{z}{k+i}': f'{z}{k+i+2}' for z in 'YH'
             for i in range(1, 1+max(spec[1:3]))}
    new = [(final.get(z, z), a, b, u) for z, a, b, u in path]
    new.extend((f'{z}{i}', side, m, False)
               for i in (k+1, k+2) for z in 'YH')
    return new


def exceptions():
    found = set()
    data = Path(__file__).with_name('mixed_centers.txt')
    for line in data.read_text().splitlines():
        if not line or line.startswith('#'):
            continue
        pre, Y, H, high, low, cuts = line.split('|')
        a, code, c, p, t = pre.split()
        s, c, p, t = map(int, (a, c, p, t))
        edges = {f'H{-i}': 'A' for i in range(1, c+1)}
        for side, entries in [('Y', Y), ('H', H)]:
            for i, v in enumerate(entries.split(), 1):
                edges[f'{side}{i}'] = v
        row = (None, list(map(int, high.split())), list(map(int, low.split())),
               [tuple(map(int, z.split(','))) for z in cuts.split()])
        audit(row)
        r = len(Y.split())
        x, y = r-p, len(H.split())-p
        # Recover all sizes and arm owners from the actual placement.
        basic = Counter(row[1]+row[2])
        slots = {z: index(z, x, y, t) for z, v in edges.items()
                 if v in ('A', 'B')}
        if s:
            slots['B'] = index('H0', x, y, t)
        assert set(slots.values()) == {j for j, _, _ in row[3]}
        counts = {z: basic[i] for z, i in slots.items()}
        sizes = counts.copy()
        for z, v in edges.items():
            if v == 'b':
                edges[z] = 'B'
                sizes['B'] += 1
            elif v not in ('A', 'B'):
                sizes[v] += 1
        assert sizes.pop('B', 0) == s
        number = [0]*4
        for z, d in sizes.items():
            assert d in (1, 2)
            number[2*(edges[z] == 'B')+d-1] += 1
        assert tuple(number) == tuple(map(int, code))
        verify(c, p, t, edges, counts, row)
        verify(c, p, t, edges, {v: m+2 for v, m in counts.items()}, row)
        found.add((s, tuple(number)))
    return found


def mixed(n):
    for a in range(1, n-2):
        for b in range(1, n-a-1):
            for c in range(1, n-a-b):
                yield a, b, c, n-a-b-c
    for i in range(1, n-1):
        for j in range(1, n-i):
            k = n-i-j
            yield i, j, k, 0
            yield i, j, 0, k
            yield k, 0, i, j
            yield 0, k, i, j


def main():
    for row in ROWS:
        audit(row)
    short = exceptions()
    total = 0
    missed = set()
    seen = set()
    for n in range(3, 17):
        for s in (0, 1, 2):
            cases = [(True, True)] if s else product((True, False), repeat=2)
            for flags in cases:
                todo = {z for z in mixed(n) if (s, z) not in short
                        and (n <= 14 or max(z) <= 4)
                        and (flags[0] or z[0]) and (flags[1] or z[2])}
                total += len(todo)
                for spec, row in product(LAYOUTS, ROWS):
                    for z, path in residues(n, s, flags, spec, row, n >= 11):
                        if z not in todo:
                            continue
                        todo.remove(z)
                        key = LAYOUTS.index(spec), ROWS.index(row)
                        if n >= 11 and key not in seen:
                            for side, m in product('AB', (1, 2)):
                                larger = extend_layout(n, spec, path, side, m)
                                inspect(n+4, s, spec, row, larger, 1)
                            seen.add(key)
                        inspect(n, s, spec, row, path, 0)
                        inspect(n, s, spec, row, path, 1)
                    if not todo:
                        break
                for z in todo:
                    missed.add((s, z, flags))
    assert not missed, missed
    print(f'Checked {len(short)} short placements and {total} cases twice.')
    print(f'Extended {len(seen)} layout and prefix combinations.')


if __name__ == '__main__':
    main()
