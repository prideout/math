#!/usr/bin/env -S uv run --no-project
"""Verify the two short tables in graceful-small-centers.md."""

from collections import Counter
from itertools import combinations_with_replacement, product

from check_mixed_centers import audit, finish
from check_slot_residues import columns, cuts_for_pairs


# rfpt, group slots, early grandchildren, early leaves, high, low, cuts,
# switch. Letters a through f are -1 through -6, and A is 10.
PLAIN = """
1110 012 . . 0121 2 000110220 1
3321 c0a 2c4c3a 12 00 . a00000 1
3430 b10 3b5b4160 26 011 . 000110 1
3321 c0a 2c4c3a 12 000 0 a00000c01 1
4431 c0a 2c4c6c3a5a 14 000 0 a00000c01 1
3420 dab 1d3d2a4a 04 baa ab a00b01 1
2440 052 706080 48 0005255 2 000530240 0
4431 c0a 2c4c6c3c50 15 aac000 aa0c 000a00c23 1
1210 b102 . . 01b211 12b 000110b11253 1
3430 b102 325b4b62 . 011 . 000110220 1
4321 cba1 2c4c3a 03 b11 a a00b01111 0
2311 e0c1 2e a2 c100 1c 000132 1
4331 a013 4a6050 26 01033 1 a00000110331 0
2540 b502 706b82 48 0b2555 . 000530240 0
4331 a213 4a6a53 06 a2123 1 a00210120341 0
4430 b102 3b5b4260 a6 012 . 000110220 0
3530 d1b2 3d5b4162 06 d2212 2b 132242 0
3421 e0ca 2c4c3a 12 cc000 0ae a00000c01 1
2311 e0c1 2e a2 00c100 001c 000c01e02154 1
3550 0526 709580A0 4A 000522556 22 000530240682 0
4420 dab0 1d3d204a c4 ba0 ab 000a00b01 0
4430 b102 3b5b4260 a6 0112 1 000110b11231 0
"""

# Further columns are flip, q, high, low and cuts for the last prefix.
SPECIAL = """
3220 014 a03024 . 01 10 000110 0 1 4 0114 . 000110
2430 b02 324b62 53 000 0 000 1 1 3 003 . 000
3520 f02 af1030bf42 da 0 0 000 0 0 3 b14 . .
4330 036 a05340 142a 0033336 3 000320 0 1 0 . . .
2220 032 1242 . 0033 330 000320 0 0 3 003 . 000
4320 ba2 cb1b3b024a . a2 2aab a00210b23 0 1 4 0015 . 000110
"""


def decode(s):
    if s == '.':
        return []
    return [96-ord(c) if c.islower() else int(c, 16) for c in s]


def chunks(s, n):
    it = iter(decode(s))
    return list(zip(*[it]*n, strict=True))


def distance(v, w):
    """As affine functions of the total number of tree edges."""
    a, i = v
    b, j = w
    return (0, abs(i-j)) if a == b else (1, i+j)


def endpoint(r, f, p, t, groups, early, leaves):
    labels = {2*(i-r+p)+t-1: (0, i) for i in range(1, r+1)}
    labels.update({2*(i-f+p)-t: (1, i) for i in range(f+1)})
    used = groups+list(early)+list(leaves)
    assert sorted(used) == sorted(labels)
    assert set(early.values()) <= set(groups)
    assert set(leaves.values()) <= set(early)
    lengths = [labels[j] for j in groups]
    lengths += [distance(labels[j], labels[k])
                for j, k in (early | leaves).items()]
    expected = [(0, i) for i in range(1, p+1)]
    expected += [(1, i) for i in range(r+f-p+1)]
    assert sorted(lengths) == sorted(expected)
    return labels


class Diagram:
    def __init__(self, line):
        data, js, first, last, h, l, cuts, s, *tail = line.split()
        self.params = decode(data)
        self.groups = decode(js)
        self.early = dict(chunks(first, 2))
        self.leaves = dict(chunks(last, 2))
        self.labels = endpoint(*self.params, self.groups,
                               self.early, self.leaves)
        self.h, self.l = decode(h), decode(l)
        self.cuts = chunks(cuts, 3)
        self.free = {j for j, a, b in self.cuts}
        cuts_for_pairs(self.h, self.l, self.cuts, self.free, len(self.h))
        counts = Counter(self.h+self.l)
        counts.update(self.early.values())
        assert self.free <= set(counts) == set(self.groups)
        self.sizes = [counts[j] for j in self.groups]
        self.w = len(self.h)-len(self.l)
        self.switch = int(s)
        self.flip = self.switch
        self.final = (0, [], [], [])
        if tail:
            t, q, h, l, cuts = tail
            self.flip = int(t)
            self.final = (int(q), decode(h), decode(l), chunks(cuts, 3))
            audit(self.final)
        assert self.switch in (0, 1) and self.flip in (0, 1)
        self.expand(self.sizes)

    def index(self, j):
        u = j-self.w
        return u+(2*self.switch-self.flip)*(-1 if u % 2 else 1)

    def new(self, z):
        return self.index(2*self.params[2]+1+z)

    def expand(self, sizes):
        h, l = self.h[:], self.l[:]
        for j, a, b in reversed(self.cuts):
            i = self.groups.index(j)
            k, rem = divmod(sizes[i]-self.sizes[i], 2)
            assert k >= 0 and not rem
            h[a:a] = [j]*k
            l[b:b] = [j]*k
        z = columns(h, l)
        assert sorted(z) == list(range(len(z)-1))+[len(z)-1+self.switch]
        group = {self.index(j): k for j, k in self.early.items()}
        group.update({self.new(y): j for j, y in zip(h+l, z)})
        assert len(group) == sum(sizes)
        assert Counter(group.values()) == dict(zip(self.groups, sizes))
        paid = Counter(self.index(j) for j in self.leaves.values())
        return group, paid, h, l

    def verify(self, sizes, counts):
        """Read the actual labels and verify the prescribed edge lengths."""
        group, paid, h, l = self.expand(sizes)
        assert set(counts) == set(group) and min(counts.values()) > 0
        r, f, p, t = self.params
        M = len(sizes)+sum(sizes)+sum(counts.values())
        label = {j: M-i if side else i
                 for j, (side, i) in self.labels.items()}
        edges = [(0, label[j]) for j in self.groups]
        edges += [(label[k], label[j])
                  for j, k in (self.early | self.leaves).items()]
        slots = {self.index(j): label[j] for j in self.early}
        a, b = r+1, M-f-1
        for j, y in zip(h+l, columns(h, l)):
            u = b-y//2 if (y+t) % 2 else a+y//2
            slots[self.new(y)] = u
            edges.append((label[j], u))
        n = len(h)+len(l)
        low = sum((z+t) % 2 == 0 for z in columns(h, l))
        a, b = a+low, b-(n-low)
        t ^= (n % 2) ^ self.flip
        demand = Counter(counts)
        demand.subtract(paid)
        assert min(demand.values()) >= 0
        high, low = finish(self.final, demand)
        for j, y in zip(high+low, columns(high, low)):
            u = b-y//2 if (y+t) % 2 else a+y//2
            edges.append((slots[j], u))
        assert sorted(u for v, u in edges) == list(range(1, M+1))
        assert sorted(abs(v-u) for v, u in edges) == list(range(1, M+1))


def shape(sizes, odd):
    return tuple(sorted(zip(sizes, odd)))


def targets(n):
    for e in combinations_with_replacement([2, 4, 6], n-1):
        for t in [1, 3, 5]:
            sizes = e+(t,)
            for odd in product(*(range(s+1) for s in sizes)):
                yield shape(sizes, odd)


def plain(d, sizes):
    group, paid, _, _ = d.expand(sizes)
    assert set(group) == set(range(sum(sizes)))
    assert all(v == 1 for v in paid.values())
    assert d.w == 2*d.params[2]+1-len(d.early)
    assert all(0 <= i-d.w < len(d.early) for i in d.early)
    free = [[i for i, k in group.items() if k == j and i not in paid]
            for j in d.groups]
    for p in (0, 1):
        color = lambda i: (i+p)//2 % 2
        mixed = [len(set(map(color, g))) == 2 for g in free]
        first = [[sum(map(color, g[:k])) for k in range(len(g)+1)]
                 for g in free]
        base = sum(map(color, paid))
        for odd in product(*(range(len(g)+1) for g in free)):
            if (sum(odd)+len(paid)) % 2 != p:
                continue
            parity = (base+sum(b[k] for k, b in zip(odd, first))) % 2
            if parity and not any(m and 0 < k < len(g)
                                  for m, k, g in zip(mixed, odd, free)):
                continue
            yield shape(sizes, odd)


def regular():
    remaining = {n: set(targets(n)) for n in (3, 4)}
    print('Required:', *(len(x) for x in remaining.values()))
    for line in PLAIN.splitlines()[1:]:
        d = Diagram(line)
        n = len(d.groups)
        lengths = [range(s, 7, 2) if j in d.free else [s]
                   for j, s in zip(d.groups, d.sizes)]
        for a in product(*lengths):
            if any(s > 2 and j not in d.free for j, s in zip(d.groups, a)):
                continue
            remaining[n].difference_update(plain(d, a))
        sizes = [s+8*(j in d.free) for j, s in zip(d.groups, d.sizes)]
        group, paid, _, _ = d.expand(sizes)
        # Leave every residual count even in this numerical example.
        d.verify(sizes, {i: 2+paid[i] for i in group})
    return remaining


def special(d, sizes, odd, ones=(), heavy=None):
    """Check a homogeneous case, marking exact units and one large odd."""
    group, paid, _, _ = d.expand(sizes)
    value = dict(zip(d.groups, odd))
    assert all(s <= 2 or j in d.free for j, s in zip(d.groups, sizes))
    assert all(value[group[i]] for i in ones)
    if heavy is not None:
        assert value[group[heavy]] and heavy not in ones
    q, high, low, cuts = d.final
    assert not low and len(high) == q
    assert all(i < q for i in ones)
    assert {i for i in group if i < q} == set(ones) | {i for i, a, b in cuts}
    assert set(range(q, max(group)+1)) <= set(group)
    end = 2*d.params[2]+1-d.w+sum(sizes)-len(d.early)
    assert end % 2 == 1 and max(group) == end-1
    assert d.switch <= d.flip
    assert (heavy is None or group[heavy] == d.groups[0 if q == 4 else 2])
    if ones:
        assert Counter(group[i] for i in ones) == Counter(
            {d.groups[0]: 2, d.groups[1]: int(q == 3)})

    # Even the first new grandchild lies beyond the fixed requests.
    bound = max(high+list(paid)+[q-1])
    assert heavy is None or heavy <= bound
    for j, a, b in d.cuts:
        assert min(d.new(2*a-j), d.new(2*b+1+j)) > bound
    for extra in [0, 4]:
        size = [s+extra*(j in d.free) for j, s in zip(d.groups, sizes)]
        places, _, _, _ = d.expand(size)
        counts = {i: 2-value[j]+2*(i == heavy)+extra*(i not in ones)
                  for i, j in places.items()}
        d.verify(size, counts)
    return shape(sizes, [s*b for s, b in zip(sizes, odd)])


def exceptions():
    a, b, c, d, e, f = [Diagram(z) for z in SPECIAL.splitlines()[1:]]
    x = special(a, [4, 2, 1], [1, 1, 0], heavy=4)
    assert x == special(b, [1, 4, 2], [0, 1, 1], heavy=0)
    assert x == special(c, [2, 4, 1], [1, 1, 0], (-2, -1, 1))
    y = special(a, [6, 4, 1], [1, 1, 0], heavy=4)
    assert y == special(a, [4, 6, 1], [1, 1, 0], heavy=4)
    assert y == special(d, [4, 6, 1], [1, 1, 0], (-6, -3))
    z = special(e, [3, 4, 2], [1, 1, 0])
    w = special(f, [4, 4, 3], [0, 0, 1])
    return {x, y, z, w}


if __name__ == '__main__':
    assert regular() == {3: exceptions(), 4: set()}
    print('Checked 22 ordinary and six special rows, including all cuts.')
