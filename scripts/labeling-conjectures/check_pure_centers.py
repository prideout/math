#!/usr/bin/env -S uv run --no-project
"""Check the two finite tables in graceful-pure-centers.md."""

from collections import Counter
from itertools import product
from pathlib import Path

from check_mixed_centers import audit, index, verify


def data(name):
    path = Path(__file__).with_name('pure_'+name+'.txt')
    for line in path.read_text().splitlines():
        if line and not line.startswith('#'):
            yield [col.split() for col in line.split('|')]


def lists(q, high, low, cuts):
    row = (q, list(map(int, high)), list(map(int, low)),
           [tuple(map(int, z.split(','))) for z in cuts])
    audit(row)
    return row


def layout(n, spec):
    """Fixed arms, same-side pairs, a leaf of an arm and a direct leaf."""
    c, x, y, t, early, d = spec
    assert x*y == 0 and min(x, y) >= -1 and d in (0, 1)
    k, rem = divmod(n+d+int(early != '-')-c-abs(x)-abs(y), 2)
    omit = 0 if early == '-' else len(early)
    if rem or k < omit:
        return
    fixed = {f'H{-i}': 'A' for i in range(1, c+1)}
    pairs = [(f'Y{i}', f'H{i}') for i in range(1, k+1) if i != omit]
    leaves = {}
    if omit:
        assert early in ('H', 'H2', 'Y', 'Y2')
        z = early[0]
        leaves[f'{z}{omit}'] = f'{z}{2*omit}'
        if z == 'Y':
            fixed[f'H{omit}'] = 'A'
        else:
            fixed[f'Y{omit}'] = 'B'
    for i in range(1, 1+max(x, -y)):
        fixed[f'Y{k+i}'] = 'B' if x > 0 else 'A'
    for i in range(1, 1+max(-x, y)):
        fixed[f'H{k+i}'] = 'B' if x < 0 else 'A'
    arms = set(fixed) | {v for pair in pairs for v in pair}
    pos = {z: index(z, x, y, t) for z in arms}
    split = k+1
    if d:
        last = max(arms, key=pos.get)
        for pair in pairs[:]:
            if last in pair:
                pairs.remove(pair)
                fixed.update(dict.fromkeys(pair, 'B'))
                split = int(last[1:])
        if fixed.pop(last) != 'B':
            return
        arms.remove(last)
        leaves[last] = 'B'
    if not set(leaves.values()) <= arms | {'B'}:
        return
    groups = [(v, (z,)) for z, v in fixed.items()]
    groups.extend(('', pair) for pair in pairs)
    assert len(arms) == n
    return groups, leaves, k-min(x, y), split


def assignments(n, s, parts, spec, row):
    """Possible counts at the two centers, retaining one witness each."""
    groups, leaves, p, split = parts
    c, x, y, t, early, d = spec
    if d > s:
        return
    q, high, low, cuts = row
    w = len(high)-len(low)
    pos = {z: index(z, x, y, t) for _, g in groups for z in g}
    if s:
        pos['B'] = index('H0', x, y, t)
    used = Counter(high+low)
    used.update(pos[z] for z in leaves.values())
    free = {j for j, r, f in cuts}
    slots = set(pos.values())
    if not (set(used) | free) <= slots:
        return
    if not set(range(q, max(slots)+1)) <= slots:
        return

    if n >= 11:
        # Ranks at or above split increase by two.
        ins = {index(f'{z}{i}', x, y, t)
               for i in (split, split+1) for z in 'YH'}
        if min(ins) < q or any(j >= min(ins) for j in set(used) | free):
            return
        assert early == '-' or split > 2*len(early)
        shifted = {i for z, i in pos.items()
                   if z != 'B' and int(z[1:]) >= split}
        assert min(shifted, default=q) >= q
        new = (slots-shifted) | {i+4 for i in shifted} | ins
        assert len(new) == len(slots)+4
        assert new == slots | set(range(max(slots)+1, max(slots)+5))

    def allowed(z, m):
        j = pos[z]
        if j >= q:
            return used[j] < m
        if j in free:
            return used[j] <= m and (m-used[j]) % 2 == 0
        return m == used[j] == 1

    def bit(z, m):
        j = pos[z]
        i = j-w
        return ((i//2 % 2)+2*((i+1)//2 % 2))*((m-used[j]) % 2)

    if s and not allowed('B', s):
        return
    start = bit('B', s) if s else 0
    for i, j in product(range(2), repeat=2):
        states = {(0, 0, 0, start): ()}
        for which, group in groups:
            choices = []
            for side, odd in zip('AB', (i, j)):
                if which and which != side:
                    continue
                for sizes in product((1, 3) if odd else (2,),
                                     repeat=len(group)):
                    f = 0
                    for z, m in zip(group, sizes):
                        if not allowed(z, m):
                            break
                        f ^= bit(z, m)
                    else:
                        path = tuple((z, side, m) for z, m in zip(group, sizes))
                        h = sizes.count(3)
                        choices.append((len(group) if side == 'A' else 0,
                                        h if side == 'A' else 0,
                                        h if side == 'B' else 0, f, path))
            states = {(a+b, l+h, r+k, u ^ f): path+step
                      for b, h, k, f, step in choices
                      for (a, l, r, u), path in states.items()}
            if not states:
                break
        for (a, h, k, bits), path in states.items():
            par = (a*i+(n-a)*j+s-sum(used.values())) % 2
            if 0 < a < n and not (bits >> par & 1):
                yield (s, a, n-a, i, j, h, k), path


def exercise(c, p, t, edges, sizes, row):
    """Check the actual vertex labels and edge lengths twice."""
    counts = sizes.copy()
    for z, v in edges.items():
        if z not in sizes:
            counts[v] -= 1
    assert min(counts.values()) >= 0
    verify(c, p, t, edges, counts, row)
    for i, (z, m) in enumerate(sizes.items()):
        if m >= 2:
            counts[z] += 2*(1+i % 3)
    verify(c, p, t, edges, counts, row)


def prefixes(todo):
    for head, high, low, cuts in data('prefixes'):
        c, x, y, t, d, q = map(int, head[:4]+head[5:])
        spec = c, x, y, t, head[4], d
        row = lists(q, high, low, cuts)
        for n in range(3, 15):
            parts = layout(n, spec)
            if not parts:
                continue
            _, leaves, p, split = parts
            for s in range(4):
                for key, path in assignments(n, s, parts, spec, row):
                    if key not in todo:
                        continue
                    todo.remove(key)
                    edges = {z: side for z, side, m in path}
                    edges.update(leaves)
                    sizes = {z: m for z, side, m in path}
                    if s:
                        sizes['B'] = s
                    exercise(c, p, t, edges, sizes, row)


def expand(c, p, t, edges, sizes, row, r, f, info, side):
    """Check the affine changes in endpoint ranks and child positions."""
    a, b, u, *block = map(int, info)
    assert len(block) == 4 and 0 <= a <= r and 0 <= b <= f
    lo, hi = (a, b) if side == 'A' else (b, a)
    assert lo <= p and hi <= r+f-p

    def rank(z):
        return {'A': 'Y0', 'B': 'H0'}.get(z, z)

    def moves(z):
        v = rank(z)
        return int(v[1:]) > (a if v[0] == 'Y' else b)

    def change(z):
        return z[0]+str(int(z[1:])+2) if moves(z) else z

    # The rank of a low or high length increases by two precisely
    # above lo or hi. This includes edges to early leaves.
    for v, z in edges.items():
        i, j = int(rank(v)[1:]), int(rank(z)[1:])
        if rank(v)[0] == rank(z)[0]:
            sign = 1 if i > j else -1
            assert sign*(moves(v)-moves(z)) == (abs(i-j) > lo)
        else:
            assert moves(v)+moves(z) == (i+j > hi)
    big = {change(v): change(z) for v, z in edges.items()}
    large = {change(z): m for z, m in sizes.items()}
    added = {f'{z}{i+n}' for z, i in [('Y', a), ('H', b)] for n in (1, 2)}
    assert not set(big) & added
    big.update(dict.fromkeys(added, side))
    large.update(dict.fromkeys(added, 1))

    def pos(z):
        return index(rank(z), r-p, f-p, t)

    assert {pos(z) for z in added} == set(block)
    growing = {pos(z) for z in sizes if moves(z)}
    _, high, low, cuts = row
    assert 0 <= u <= len(high)
    assert all((j in growing) == (i >= u) for i, j in enumerate(high))
    new_high = high[:u]+block+[j+4 for j in high[u:]]
    new_low = [j+4*(j in growing) for j in low]
    new_cuts = []
    for j, i, h in cuts:
        step = 4*(j in growing)
        assert (i >= u if step else i <= u)
        new_cuts.append((j+step, i+step, h))
    # Cut coordinates must stay ordered for every repetition.
    slopes = [int(j in growing) for j, i, h in cuts]
    assert slopes == sorted(slopes)
    expanded = (None, new_high, new_low, new_cuts)
    audit(expanded)
    exercise(c, p+2, t, big, large, expanded)


def short_rows():
    for head, Y, H, high, low, cuts, *info in data('loops'):
        s, c, p, t = map(int, head)
        row = lists(None, high, low, cuts)
        edges = {f'H{-i}': 'A' for i in range(1, c+1)}
        for z, entries in [('Y', Y), ('H', H)]:
            for i, v in enumerate(entries, 1):
                edges[f'{z}{i}'] = v
        r, f = len(Y), len(H)
        owners = {z: v for z, v in edges.items() if v in ('A', 'B')}
        slots = {z: index(z, r-p, f-p, t) for z in owners}
        if s:
            slots['B'] = index('H0', r-p, f-p, t)
        used = Counter(row[1]+row[2])
        sizes = {z: used[i] for z, i in slots.items()}
        for z, v in edges.items():
            if z in owners:
                continue
            if v == 'b':
                edges[z] = v = 'B'
            assert v in sizes
            sizes[v] += 1
        assert sizes.get('B', 0) == s
        assert set(used) <= set(slots.values())
        required = {slots[z] for z, m in sizes.items() if m >= 2}
        assert required == {j for j, i, h in row[3]}
        exercise(c, p, t, edges, sizes, row)
        permitted = ''
        if info:
            (side, *params), = info
            permitted = 'AB' if side == 'X' else side
            if side == 'X':
                assert params[0] == params[1]
            for side in permitted:
                expand(c, p, t, edges, sizes, row, r, f, params, side)
        arms = [[sizes[z] for z in owners if owners[z] == side]
                for side in 'AB']
        for group in arms:
            assert set(group) <= {1, 2, 3}
            assert len({m % 2 for m in group}) == 1
        yield (s, *map(len, arms), *(g[0] % 2 for g in arms),
               *(g.count(3) for g in arms)), permitted


def covered(key, base, permitted):
    s, a, b, i, j, h, k = key
    d, u, v, f, g, r, l = base
    if (s, i, j, h, k) != (d, f, g, r, l):
        return False
    for side, n, start, odd, heavy in [('A', a, u, i, h), ('B', b, v, j, k)]:
        if n < start or (n-start) % 4:
            return False
        if n > start and not (odd and side in permitted):
            return False
        if a+b >= 11 and n >= 4:
            # We keep the largest arms. Thus all discarded ones are
            # units if the retained side contains a unit.
            if not (odd and heavy < n and side in permitted):
                return False
    return True


def cases():
    for n in range(3, 15):
        for a in range(1, n):
            b = n-a
            for s, i, j in product(range(4), range(2), range(2)):
                for h, k in product(range(a*i+1), range(b*j+1)):
                    if i == j == 1 and s == h == k == 0:
                        continue
                    yield s, a, b, i, j, h, k


def main():
    todo = set(cases())
    total = len(todo)
    short = list(short_rows())
    todo = {key for key in todo if not any(covered(key, *z) for z in short)}
    print(f'{len(short)} short rows cover {total-len(todo)} cases.')
    prefixes(todo)
    assert not todo, sorted(todo)[:10]
    print(f'Checked all {total} cases and their extension conditions.')


if __name__ == '__main__':
    main()
