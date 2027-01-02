#!/usr/bin/env -S uv run --no-project
"""Small constructive tests for workbook/graceful-two-anchors.md."""

from collections import Counter
from itertools import combinations, product
from math import log

from check_mixed_gaps import balanced, example
from check_padding import pack, split


def signs(D, L, R):
    """A minimum number of flips from an initial short signed sum."""
    if len(R) % 2:
        return None
    active = Counter()
    target = 0
    for a, row in ((1, L), (-1, R)):
        odds = []
        for d, m in Counter(row).items():
            for s in (-1, 1):
                active[a, d, s] = m//2
            if m % 2:
                odds.append(d)
        size = 1 if a == 1 else 2
        for i in range(0, len(odds), size):
            chunk = odds[i:i+size]
            value = chunk[0]-sum(chunk[1:])
            s = -1 if target*value > 0 else 1
            target += s*value
            for j, d in enumerate(chunk):
                active[a, d, s*(-1)**j] += 1
    assert abs(target) <= 2*D
    if target % 2:
        return None
    # Each translation flip has cost one. For a reflection exchange
    # charge one only for the positive half.
    dp = {(0, 0): (0, ())}
    for key, count in active.items():
        a, d, s = key
        for _ in range(count):
            for (u, v), (cost, changed) in list(dp.items()):
                t = cost + (a == 1 or s > 0)
                if t >= 4*D:
                    continue
                dest = (u+s*d, v+(a < 0)*s)
                if dest not in dp or t < dp[dest][0]:
                    dp[dest] = (t, changed+(key,))
    answer = dp.get((target//2, 0))
    if not answer:
        return None
    for a, d, s in answer[1]:
        active[a, d, s] -= 1
        active[a, d, -s] += 1
    for a, d, s in active:
        v = min(active[a, d, s], active[a, d, -s])
        active[a, d, s] -= v
        active[a, d, -s] -= v
    assert sum(s*d for (_, d, s) in active.elements()) == 0
    assert sum(s for (a, _, s) in active.elements() if a < 0) == 0
    return list(active.elements())


def units(D, active, f):
    """Order signed blocks of steps so every partial sum stays bounded."""
    if sum(s for a, _, s in active if a == 1) < 0:
        active = [(a, d, -s) for a, d, s in active]
    neg = [d for a, d, s in active if a == s == -1]
    pos = [d for a, d, s in active if a < 0 < s]
    choices = [(y-x, [(-1, x), (-1, y)]) for x, y in zip(neg, pos)]
    for a, d, s in active:
        if a == 1:
            T = [(1, d)]
            choices.append((s*d, T if s > 0 else [(-1, f), *T, (-1, f)]))
    word, v = [], 0
    while choices:
        i = next(j for j, (x, _) in enumerate(choices) if v*x <= 0)
        value, moves = choices.pop(i)
        word.extend(moves)
        v += value
        assert abs(v) <= 2*D
    assert v == 0
    return word


def formal(word, D, x=0):
    s, j = 1, x//2
    path = [(s, j+4*D)]
    for a, d in word:
        s *= a
        j += s*d
        assert abs(j) <= 4*D
        path.append((s, j+4*D))
    assert path[0] == path[-1]
    return list(split(path))


def odd_words(n, L, R, f):
    """Choose and arrange at most two lists with odd reflection count."""
    odd = lambda row: [x for x, c in Counter(row).items() if c % 2]
    l, r = odd(L), odd(R)
    if not any(x % 2 for x in l) and all((x+n-1) % 2 for x in r):
        extra = [x for x in R if not (x+n-1) % 2]
        if extra:
            r.extend([extra[0]]*2)
        else:
            l.extend([next(x for x in L if x % 2)]*2)
    if not r:
        r.extend([f, f])
    if not len(r) % 2:
        even = [x for x in r if not (x+n-1) % 2]
        if even:
            r.remove(even[0])
            yield [(-1, even[0])]
        else:
            x = next(x for x in l if x % 2)
            l.remove(x)
            yield [(1, x), (-1, r.pop())]
    u, word = 0, []
    for x in l:
        if u*x > 0:
            word.extend([(-1, f), (1, x), (-1, f)])
            u -= x
        else:
            word.append((1, x))
            u += x
    yield word+[(-1, x) for x in sorted(r)]


def odd_walks(D, n, words):
    """Keep disjoint simple odd cycles and lift all even words."""
    keep, cycles = [], []

    def cut(walk):
        seen = {}
        for j, (x, _) in enumerate(walk):
            if x in seen:
                i = seen[x]
                first, second = walk[i:j], walk[j:]+walk[:i]
                if sum(a < 0 for _, (a, _) in first) % 2:
                    first, second = second, first
                word = [step for _, step in first]
                cycles.extend(formal(word, D, first[0][0]))
                return cut(second)
            seen[x] = j
        keep.append(walk)

    for word in words:
        h = 0
        for a, d in word:
            h = a*h+d
        x, path = h, []
        assert (x+n-1) % 2 == 0 and abs(x) <= 2*D
        for a, d in word:
            path.append((x, (a, d)))
            x = a*x+2*d
            assert abs(x) <= 8*D
        assert x == h
        cut(path)
    if len(keep) == 2:
        p, q = keep
        for i, (x, _) in enumerate(p):
            for j, (y, _) in enumerate(q):
                if x == y:
                    both = p[i:]+p[:i]+q[j:]+q[:j]
                    cycles.extend(formal([z for _, z in both], D, x))
                    return {}, cycles
    return dict(v for walk in keep for v in walk), cycles

def place(D, L, R, f, e=None, parity=0):
    """Use all requested moves, plus as many identity moves as needed."""
    W = 16*D+1
    B = int((log(2*W)+22*D*log(1+1/(8*D+1)))/log(2))
    center = 8*D+1 if e is None else abs(e)+2
    w = 4*D+2*W*B+center
    w += (w+len(L)+len(R)+(e if e is not None else parity)) % 2
    n = w+len(L)+len(R)
    assert D >= 1 and max(map(abs, L+R)) <= D and not L.count(0)
    assert R.count(f) >= 16*D
    if (sum(L)+sum(R)+(n-1)*len(R)) % 2:
        return None
    exceptional = all((x+n-1) % 2 for x in R) and not any(x % 2 for x in L)
    if e is not None or exceptional:
        active = signs(D, L, R)
        if active is None:
            return None
        word = units(D, active, f)
        short = Counter(word)
        keep, cycles = {}, formal(word, D)
    else:
        words = list(odd_words(n, L, R, f))
        short = Counter(step for word in words for step in word)
        keep, cycles = odd_walks(D, n, words)
    assert short.total() <= 22*D
    blocks = pack(cycles, (-1, 1), 8*D+1, 8*D+1)
    assert len(blocks) <= B

    wanted = Counter([(1, d) for d in L]+[(-1, d) for d in R])
    todo = wanted.copy()
    todo.subtract(short)
    todo[-1, f] -= 4*D
    assert all(c >= 0 and c % 2 == 0 for c in todo.values())
    used = {}
    a = l = 0
    b = h = n-1

    def step(move):
        nonlocal a, l, b, h
        if move in "UD":
            action = (1, l-a)
        else:
            action = (-1, a+h+1-n)
        if move in "DR":
            i = a
            a += 1
        else:
            i = b
            b -= 1
        if move in "UR":
            h -= 1
        else:
            l += 1
        used[i] = action

    def visit(action, pair):
        for _ in range(todo.pop(action, 0)//2):
            for move in pair:
                step(move)
                assert used[next(reversed(used))] == action

    crossed = False
    for v in "D"*D+"U"*(2*D)+"D"*D:
        step(v)
        y = n-1-a-h
        visit((-1, -y), "RL")
        if y == -f and not crossed:
            crossed = True
            for u in "L"*D+"R"*(2*D)+"L"*D:
                step(u)
                visit((1, l-a), "UD")
    assert a == l and h == b and a+b == n-1 and not any(todo.values())
    assert b-a+1 >= 2*len(blocks)*W+center
    for M in blocks:
        for (s, j), (t, k) in M.items():
            i = b-W+1+j if s > 0 else a+W-1-j
            v = b-W+1+k if t > 0 else a+W-1-k
            used[i] = (1, v-i) if s == t else (-1, v+i+1-n)
        a += W
        b -= W
    for x, act in keep.items():
        i = (x+n-1)//2
        assert a <= i <= b
        used[i] = act
    choices = [used.get(i, (1, 0)) for i in range(n)]
    wanted[1, 0] += w
    assert Counter(choices) == wanted
    lengths = [(i if t > 0 else n-1-i)+d for i, (t, d) in enumerate(choices)]
    assert sorted(lengths) == list(range(n))
    if e is not None:
        h = (n+e)//2
        assert choices[h-1:h+1] == [(1, 0)]*2
        for i, (a, _) in enumerate(choices):
            assert (lengths[i] >= h) == ((i >= h) if a > 0 else (i < h))
    return choices


def main():
    for k in range(5):
        for row in product((-2, -1, 1, 2), repeat=k):
            for i in range(0, k+1, 2):
                L, R = row[i:], row[:i]
                if R:
                    assert (signs(2, L, R) is not None) == balanced(L, R)
    passed = 0
    for D in range(1, 5):
        for f in (-D, 0, D):
            for L in ([], [1]*3+[-1], [D, -1], [-D]*8+list(range(1, D+1))):
                for extra in ([], [-D], [0, 1], [0, D, -1, 1]):
                    R = [f]*(16*D)+extra
                    for parity in (0, 1):
                        ans = place(D, L, R, f, parity=parity)
                        passed += ans is not None
                    if len(R) % 2 == 0:
                        ok = signs(D, L, R) is not None
                        assert (place(D, L, R, f, -5) is not None) == ok
                        passed += ok
    for f in (0, 2, 4):
        for L, extra in (([2]*14, []), ([2], [1, 3]), ([1, 3], [0, 4])):
            R = [f]*64 + extra
            ans = place(4, L, R, f, 4)
            parents = {i: (4-d if t > 0 else 5+d)
                       for i, (t, d) in enumerate(ans) if (t, d) != (1, 0)}
            example(len(ans), parents)
            passed += 1
    for t in (2, 4):
        for D in (3, 4):
            for n in range(t+2, t+2+(D-2)*t//2):
                assert all(D*t+2*(n-1)-2*(i+j) > 0
                           for i, j in combinations(range(n), 2))
    print(f"{passed} actual mixed insertions, including nine into a path.")


if __name__ == "__main__":
    main()
