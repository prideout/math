#!/usr/bin/env -S uv run
# /// script
# requires-python = ">=3.10"
# ///
"""Replay the slides for the exceptional length m-1 in narrow staircases.

Usage: uv run replay_exceptional_length.py one|two L R TRIALS [SEED]

Mode `one` replays the contacts in the proof for L+R = m-3, and mode `two`
those in the proof for m-4 <= L+R <= m-3. The steps of the moving lemma are
replaced by random slides that keep the contracted edges, until the next label
of the proof is reached. All other slides are the ones in the text. Each slide
is checked, and so is the conclusion of each case.
"""
import random
import sys
from collections import Counter


class Tree:
    """Free labels 1..m and the root 0. low[c] is the lower end of e_c."""

    def __init__(self, L, R, m, fixed):
        self.L, self.R, self.m = L, R, m
        self.low = {max(p, q) - min(p, q): min(p, q) for p, q in fixed}
        assert len(self.low) == len(fixed)
        self.fixed = set(self.low)
        hung = {x for p, q in fixed for x in (p, q) if 1 <= x <= m}
        labels = [x for x in range(1, m + 1) if x not in hung]
        lengths = [c for c in range(1, m + 1) if c not in self.low]
        # The contracted labels form a tree, so the numbers agree.
        assert len(labels) == len(lengths)
        match = {}

        def place(x, seen):
            order = lengths[:]
            random.shuffle(order)
            for c in order:
                if c not in seen and (x - c >= 1 - L or x + c <= m + R):
                    if 1 <= x - c and x + c <= m:
                        continue
                    down = 1 - L <= x - c <= 0
                    if not down and not m < x + c <= m + R:
                        continue
                    seen.add(c)
                    if c not in match or place(match[c][0], seen):
                        match[c] = (x, x - c if down else x)
                        return True
            return False

        for x in labels:
            assert place(x, set())
        for c, (_, low) in match.items():
            self.low[c] = low

    def node(self, x):
        assert 1 - self.L <= x <= self.m + self.R, x
        return x if 1 <= x <= self.m else 0

    def below(self, c):
        near = {}
        for d, p in self.low.items():
            if d != c:
                a, b = self.node(p), self.node(p + d)
                near.setdefault(a, []).append(b)
                near.setdefault(b, []).append(a)
        seen, todo = {0}, [0]
        while todo:
            for b in near.get(todo.pop(), []):
                if b not in seen:
                    seen.add(b)
                    todo.append(b)
        return set(range(1, self.m + 1)) - seen

    def can(self, p, q, c=None):
        c = c or abs(p - q)
        F = self.below(c)
        return (self.node(p) in F) != (self.node(q) in F)

    def slide(self, p, q):
        assert self.can(p, q), (p, q)
        self.low[abs(p - q)] = min(p, q)

    def home(self, z):
        """Move the edge of length m-1 to the root at the label z."""
        h = self.m - 1
        assert 2 <= z < self.m
        w = z - h if z - h >= 1 - self.L else z + h
        assert self.node(w) == 0
        self.slide(z, w)

    def parent(self, x):
        """Length of the edge from x toward the root."""
        sets = {c: self.below(c) for c in self.low}
        return min((c for c in sets if x in sets[c]), key=lambda c: len(sets[c]))

    def mix(self, n, allowed=lambda t: True):
        free = [c for c in self.low if c not in self.fixed]
        for _ in range(n):
            c = random.choice(free)
            F = self.below(c)
            x = random.choice(sorted(F))
            y = x + random.choice((c, -c))
            if 1 - self.L <= y <= self.m + self.R and self.node(y) not in F:
                old = self.low[c]
                self.low[c] = min(x, y)
                if not allowed(self):
                    self.low[c] = old

    def until(self, found, tries=4000, allowed=lambda t: True):
        for _ in range(tries):
            r = found(self)
            if r is not None:
                return r
            self.mix(3, allowed)
        return None

    def contract(self, *lengths):
        self.fixed |= set(lengths)


def contact(f, block, skip=()):
    """Look for z in F_f with a neighbor g at distance f in the block."""

    def found(t):
        pairs = [(z, g) for z in t.below(f) for g in (z - f, z + f) if g in block]
        pairs = [p for p in pairs if p[0] not in skip]
        return random.choice(pairs) if pairs else None

    return found


def holds(f, z):
    return lambda t: z if z in t.below(f) else None


def up(v, m):
    return v, v + m


# ---------------------------------------------------------------- L+R = m-3


def unit_walk(L, R):
    m, s = L + R + 3, R + 2
    w, v = s - 1, random.randint(2, R)
    if v == w:
        return None
    t = Tree(L, R, m, [up(v, m), up(w, m - 1), (w, s)])
    t.mix(100)
    z, g = t.until(contact(2, {v, w, s}))
    if g == v:
        if z < v:
            t.slide(z, v)
            t.slide(z, z + m)
            return "v decreases"
        return "passes v"
    assert z in (w - 2, w - 1, w + 2, w + 3)
    t.slide(z, g)
    t.home(z)
    assert w in t.below(1) if g == s else t.parent(w) == 2
    return f"on {'s' if g == s else 'w'}"


def steps_of_two(L, R):
    m, s = L + R + 3, R + 2
    w, v = s - 2, random.randint(2, R - 2)
    t = Tree(L, R, m, [up(v, m), (v, v + 1), up(w, m - 1), (w, s)])
    t.mix(100)
    i, j = s + 2, s + 3
    z = t.until(lambda t: next((z for z in [i, w - 3, s - 3, w + 3, s + 3]
                                if z in t.below(3)), None))
    if z is None:
        return None
    if z != i:
        g = w if z in (w - 3, w + 3) else s
        t.slide(z, g)
        t.home(z)
        assert w in t.below(2) if g == s else t.parent(w) == 3
        return "contact"
    if j in t.below(3):
        t.slide(j, s)
        t.home(j)
        assert w in t.below(2)
        return "j in F_3"
    for x in (i, j):
        if x in t.below(2):
            t.home(x)
            assert w in t.below(2)
            return "i or j in F_2"
    t.slide(s, i)
    assert s in t.below(3)
    t.slide(s, j)
    t.contract(3, 2)
    # Path version of the moving lemma: here random slides of all but the
    # contracted edges, then the two slides of that proof.
    done = last_slides(t, j, i, i + 2, 2)
    if not done:
        return None
    assert {s, j} <= t.below(2)
    t.slide(s, w)
    t.home(j)
    assert w in t.below(2)
    return "path j, s, i"


def last_slides(t, top, x, w, c):
    """The last two slides of the moving lemma. The edge e_c hangs x below
    top, and w = x+c or x-c has to be outside the branch at top."""
    k = t.parent(top)

    def found(t):
        S, B = t.below(k), t.below(c)
        if top not in S or t.parent(top) != k:
            return None
        pairs = [(b, y) for b in B for y in (b - k, b + k)
                 if 1 - t.L <= y <= t.m + t.R and t.node(y) not in B]
        out = [p for p in pairs if t.node(p[1]) not in S]
        if out:
            return out[0], False
        if pairs and t.node(w) not in S:
            return pairs[0], True
        return None

    old = set(t.fixed)
    t.contract(k, c)
    r = t.until(found)
    t.fixed = old
    if r is None:
        return False
    (b, y), two = r
    if two:
        t.slide(x, w)
    t.slide(b, y)
    return True


def q_to_p(L, R, exceptional=1):
    """The unit step from q to p with q = R+2. Also for L+R = m-4."""
    m, v = L + R + 2 + exceptional, R - 1
    a, b, p, q = v - 1, v + 1, v + 2, v + 3
    t = Tree(L, R, m, [up(v, m), (v, b), (b, q), up(p, m - 1)])
    t.mix(100)
    block = {v, b, p, q}
    z, g = t.until(contact(3, block))
    if g in (v, b) and z < v:
        t.slide(z, g)
        assert g == v or z in t.below(1)
        return "v decreases"
    t.slide(z, g)
    t.contract(3)
    if g == p:
        t.home(z)
        top = 3
    else:
        top = m - 1
    # Prune at p.
    if t.until(lambda t: None if a in t.below(top) else 0) is None:
        return None
    if a in t.below(1):
        return "v decreases"
    t.slide(p, q)
    if g != p:
        t.home(z)
    if g == q:
        t.slide(a, b)
        t.slide(b, p)
        assert_path(t, a, b, p)
        return "z = v+6"
    if g == b:
        t.slide(a, p)
    t.slide(a, b)
    t.contract(2)
    assert t.parent(p) == 3
    if not last_slides(t, p, q, q + 1, 1):
        return None
    assert p in t.below(1)
    if b in t.below(1):
        assert a in t.below(1)
        return "v decreases"
    t.slide(b, p)
    assert_path(t, a, b, p)
    return f"z on {'p' if g == p else 'b'}"


def assert_path(t, a, b, p):
    assert {a, b, p} <= t.below(t.parent(a))
    assert t.below(2) >= {b, p} and a not in t.below(2)
    assert p in t.below(1) and b not in t.below(1)


def last_path(L, R, exceptional=1):
    """The path a, b, p with p = R+2, where e_h hangs a on the root."""
    m, v = L + R + 2 + exceptional, R
    a, b, p, q = v - 1, v + 1, v + 2, v + 3
    t = Tree(L, R, m, [up(v, m), up(a, m - 1), (a, b), (b, p)])
    t.mix(100)
    z, g = t.until(contact(3, {a, v, b, p}))
    if g != v or z < v:
        return settle(t, z, g, a, b, p, v)
    assert z == q
    t.slide(v, q)
    if exceptional == 1:
        t.slide(q, p)
        t.slide(a, p)
        t.home(q)
        assert a in t.below(1)
        return "q on v"
    # Here q cannot take length m-1, and we use length 4.
    t.contract(3)
    z, g = t.until(contact(4, {a, v, b, p, q}))
    if g not in (v, q) or z < v:
        return "4: " + settle(t, z, g, a, b, p, v)
    t.slide(z, g)
    if g == q:
        t.slide(q, p)
        t.slide(a, p)
    else:
        t.slide(p, q)
        t.slide(a, p)
        t.slide(q, z)
        t.slide(a, q)
    t.home(z)
    assert a in t.below(1)
    return f"4: on {'q' if g == q else 'v'}"


def settle(t, z, g, a, b, p, v):
    t.slide(z, g)
    if g == v:
        t.slide(z, z + t.m)
        return "v decreases"
    c = abs(z - g)
    t.home(z)
    if g == p:
        assert a in t.below(1)
        return "on p"
    assert min((len(t.below(k)), k) for k in t.low
               if {a, b, p} <= t.below(k))[1] == c
    return "on a or b"


# ------------------------------------------------------ m-4 <= L+R <= m-3


def jump(L, R, d):
    """Move e_{m-1} away from w in {R-1, R, R+1} with a block below w."""
    m = L + R + 2 + d
    w = random.choice((R - 1, R, R + 1))
    v = random.randint(2, min(R, w - 1))
    t = Tree(L, R, m, [up(v, m), up(w, m - 1)])
    t.mix(60)
    block = [0]
    # If w is least, then contacts from the left do not occur.
    left = range(1, w) if random.random() < 0.9 else ()
    while True:
        f = len(block)
        labels = {w + x for x in block}
        gap = [x for x in range(f) if x not in block]
        assert len(gap) <= 1 and f <= 5

        def found(t):
            r = contact(f, labels | {v}, left)(t)
            if r is None and gap and w + gap[0] in t.below(f):
                return w + gap[0], None
            return r

        r = t.until(found)
        if r is None:
            return None
        z, g = r
        if g is None:
            y = z + f
            assert y >= R + 4
            if z in t.below(m - 1):
                if y in t.below(m - 1):
                    t.home(y)
                    return "jump from the gap"
                t.slide(z, y)
            if block == [0, 1, 3]:
                t.slide(z, w + 1)
            elif block == [0, 1, 2, 4]:
                t.slide(z, w + 4)
            else:
                assert block == [0, 1, 3, 4]
                t.slide(z, w + 1)
            t.slide(w, w + f)
            block = list(range(f + 1))
            check_block(t, w, block)
            t.contract(f)
            count["gap " + "".join(map(str, range(f + 1)))] += 1
            continue
        if g == v:
            if z > v:
                t.mix(20)
                continue
            t.slide(z, v)
            t.slide(z, z + m)
            return "v decreases"
        t.slide(z, g)
        if z < w:
            t.home(z)
            return "w decreases"
        if z >= R + 4:
            assert z <= R + 8
            t.home(z)
            return f"jump by {f}"
        block = sorted(block + [z - w])
        check_block(t, w, block)
        t.contract(f)


def check_block(t, w, block):
    near = {w}
    for _ in block:
        for c in range(1, len(block)):
            p, q = t.low[c], t.low[c] + c
            if p in near or q in near:
                near |= {p, q}
    assert near == {w + x for x in block}
    assert near <= t.below(t.m - 1)


count = Counter()


def main():
    mode, L, R, trials = sys.argv[1], *map(int, sys.argv[2:5])
    random.seed(int(sys.argv[5]) if len(sys.argv) > 5 else 1)
    if mode == "one":
        parts = [unit_walk, steps_of_two, q_to_p, last_path]
        runs = [(f.__name__, lambda f=f: f(L, R)) for f in parts]
    else:
        runs = [(f"{f.__name__} d={d}", lambda f=f, d=d: f(L, R, d))
                for d in (1, 2) for f in (jump, last_path)]
    for name, run in runs:
        count.clear()
        for _ in range(trials):
            count[run() or "no contact found"] += 1
        print(f"{name}:")
        for key, n in sorted(count.items()):
            print(f"  {key}: {n}")


main()
