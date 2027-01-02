#!/usr/bin/env -S uv run --no-project
"""Verify the grid walks and construct the diameter-five labelings."""

from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path

from check_pendant_paths import check_tree


ROOT = Path(__file__).resolve().parents[2] / "workbook"


def tables(name):
    for t in (ROOT / name).read_text().split("```text\n")[1:]:
        yield [line.split() for line in t.split("\n```")[0].splitlines()[1:]]


SHORT, = tables("graceful-center-walks.md")
PREFIX, EXCEPTIONS, PAIRS = tables("graceful-diameter-five.md")
WALKS = dict(SHORT)
START = {"-": (0, 0), "b": (1, 0), "bb": (2, 0), "a": (0, -1), "A": (0, 1)}
FLIP = str.maketrans("UDRL", "RLUD")
BACK = str.maketrans("UDRL", "DULR")


def step(x, y, d):
    return x+(d == "R")-(d == "L"), y+(d == "U")-(d == "D")


def lines(start, P):
    x, y = start
    H, V = Counter(), Counter()
    for d in P:
        assert d in "RLUD"
        if d in "RL":
            H[y] += 1
        else:
            V[x] += 1
        x, y = step(x, y, d)
    return H, V, (x, y)


def kind(a):
    return {0: "-", 1: "o", 2: "e"}[a]


def pair(x, y):
    assert x in (1, 2) and y in (1, 2)
    return {2: "O", 3: "M", 4: "E"}[x+y]


def word_walk(blocks):
    """The repeatable blocks may shift which side goes first."""
    P = ""
    odd = False
    for w in blocks:
        if w in WALKS:
            Q = WALKS[w]
        else:
            a, b = w.count("o"), w.count("e")
            assert w == "o"*a + "e"*b
            Q = ("UR"*len(w))[:len(w)]
            Q += Q[a:][::-1].translate(BACK)
        P += Q.translate(FLIP) if odd else Q
        odd ^= bool(len(w) % 2)
    return P


def finish(C, g):
    """Return a word for the remaining pairs, or None at an exception."""
    if g in "aA":
        C = C[2:]+C[:2]
    u, v, x, y = C
    if min(C) < 0 or (u+v) % 2 or (x+y) % 2 != (g != "-"):
        return None
    O, E = u+x, v+y
    if g == "-":
        if v % 2 and y % 2:
            if O >= 4:
                return ["eoooe", "o", "o"*(O-4)+"e"*(E-2)]
            if E >= 4:
                return ["eoeeoe", "o"*(O-2)+"e"*(E-4)]
            return None
        return ["o"*O+"e"*E]
    if y and (v % 2 == 0 or y % 2):
        return ["o"*O+"e"*E]
    if v % 2 == 0:
        assert not y
        if v % 4 == 0:
            return ["o"]*(O-1)+["eeee"]*(E//4)+["o"]
        if not u:
            return None
        return ["o"]*(O-3)+["eeee"]*((E-2)//4)+["eooeo"]
    if E % 4 == 3:
        return ["o"]*(O-1)+["eeee"]*((E-3)//4)+["eeeo"]
    if O >= 4:
        return ["o"]*(O-4)+["eeee"]*((E-1)//4)+["eoooo"]
    if E >= 5:
        return ["eeee"]*((E-5)//4)+["eeoeeeo"]
    return None


def shape(s, c, g, k, P):
    H, V, _ = lines(START[g], P)
    assert H.pop(0, 0) == s
    assert set(H) == set(range(1, k+1+(g == "A"))) | ({-1} if c else set())
    assert set(V) == set(range(1, k+1+g.count("b")+(g == "a")))
    pairs = "".join(pair(H[i], V[i]) for i in range(1, k+1))
    end = "".join(kind(V[k+i+1]) for i in range(g.count("b")+(g == "a")))
    if g == "A":
        end = kind(H[k+1])
    return kind(H[-1]), pairs, end or "-"


@lru_cache(None)
def options(s, ab):
    """The prefix has at most two pairs. Try their two center choices."""
    out = []
    for ss, bits, c, g, P, *codes in PREFIX:
        if (int(ss), bits) != (s, ab):
            continue
        c, P = int(c), P.strip("-")
        a = codes[0] if c else "-"
        B = codes[-1].strip("-")
        r = len(B)
        H, V, pos = lines(START[g], P)
        assert pos == (r+(g != "A"), r+(g == "A"))
        assert H.pop(0, 0) == s and kind(H[-1]) == a
        assert "".join(pair(H[i], V[i]) for i in range(1, r+1)) == B
        for slots in product((0, 2), repeat=r):
            used = [int(a == "o"), int(a == "e"), 0, 0]
            for i, code in zip(slots, B):
                used[i] += {"M": 1, "O": 2, "E": 0}[code]
                used[i+1] += {"M": 1, "O": 0, "E": 2}[code]
            out.append((c, g, P, tuple(used)))
    return out


def exceptional(C, s):
    for ss, z, c, g, *parts in EXCEPTIONS:
        if int(ss) != s:
            continue
        u, v, x, y = (a-int(b) for a, b in zip(C, z))
        if y or v % 4 or v < 0 or (v and z != "1421+"):
            continue
        if u % 2 or x % 2 or (u and z not in ("2131+", "2141+")):
            continue
        if u < 0 or x < 0 and z not in ("2131+", "2141+"):
            continue
        i, j = (u+x)//2, v//4
        if i < 0 or i and not z.endswith("+"):
            continue
        P = "".join(parts).replace("W", "UR"*i).replace("Z", "RU"*i)
        return int(c), g, P.replace("F", WALKS["eeee"]*j)
    if s == 2:
        res = exceptional(C, 0)
        if res:
            c, g, P = res
            return c, g, "LR"+P
    return None


def construct(C, s):
    u, v, x, y = C
    for c, g, P, used in options(s, f"{(u+v)%2}{(x+y)%2}"):
        T = finish(tuple(a-b for a, b in zip(C, used)), g)
        if T is not None:
            Q = word_walk(T)
            return c, g, P+(Q.translate(FLIP) if g == "A" else Q)
    return exceptional(C, s)


def counts(L):
    o = sum(x % 2 for x in L)
    return o, len(L)-o


def distribution(C, s, plan):
    """Assign each entire pair to one center, checking both parities."""
    c, g, P = plan
    k, r = divmod(sum(C)-c-len(g.strip("-")), 2)
    assert k >= 0 and not r
    a, pairs, end = shape(s, c, g, k, P)
    left = list(C)
    owner = {}
    if c:
        owner["H", -1] = 0
        left[int(a == "e")] -= 1
    for i, z in enumerate(end.strip("-"), k+1):
        owner["H" if g == "A" else "Y", i] = int(g[0] == "b")
        left[2*(g[0] == "b")+(z == "e")] -= 1
    assert min(left) >= 0
    for h in range(pairs.count("M")+1):
        if h > min(left[:2]) or (left[0]-h) % 2 or (left[1]-h) % 2:
            continue
        needs = dict(M=h, O=(left[0]-h)//2, E=(left[1]-h)//2)
        if all(pairs.count(z) >= n for z, n in needs.items()):
            break
    else:
        raise AssertionError((C, s, plan))
    for i, z in enumerate(pairs, 1):
        f = int(needs[z] == 0)
        owner["H", i] = owner["Y", i] = f
        needs[z] -= 1-f
    H, V, _ = lines(START[g], P)
    actual = [0]*4
    for (z, i), side in owner.items():
        actual[2*side+((H if z == "H" else V)[i] == 2)] += 1
    assert tuple(actual) == C
    return owner


def label(A, B, direct, extra):
    """A and B list the arm sizes. The direct leaves are at B, extra at A."""
    C = counts(A)+counts(B)
    s = 0 if not direct else 2-direct % 2
    c, g, P = plan = construct(C, s)
    owner = distribution(C, s, plan)
    m = 1+len(A+B)+sum(A+B)+direct
    M = m-c
    edges = [(0, M)]
    for (z, i), side in owner.items():
        edges.append((side*M, i if z == "Y" else M-i))
    lengths = set(range(1, m+1)) - {abs(i-j) for i, j in edges}
    free = set(range(m+1)) - {z for e in edges for z in e}
    l, h, a, b = min(lengths), max(lengths), min(free), max(free)
    assert len(free) == len(lengths) == b-a+1 == h-l+1
    assert (a-l, M-a-h) == START[g]
    H, V, _ = lines(START[g], P)
    spare = {M: direct-s}
    arms = [list(A), list(B)]
    for (z, i), side in owner.items():
        n = H[i] if z == "H" else V[i]
        t = next(t for t in arms[side] if (t-n) % 2 == 0)
        arms[side].remove(t)
        spare[M-i if z == "H" else i] = t-n
    assert not any(arms)
    for d in P:
        p = a-l if d in "UD" else a+h
        moves = ("UD" if d in "UD" else "RL")*(spare[p]//2)+d
        spare[p] = 0
        for step_name in moves:
            z = a if step_name in "DR" else b
            w = l if step_name in "DL" else h
            assert abs(z-p) == w
            edges.append((p, z))
            if step_name in "DR":
                a += 1
            else:
                b -= 1
            if step_name in "DL":
                l += 1
            else:
                h -= 1
    assert not any(spare.values()) and l == h+1 and a == b+1
    edges.extend((0, m+i+1) for i in range(extra))
    check_tree(edges)
    return edges


def verify_tables():
    for i, (w, P) in enumerate(SHORT):
        H, V, pos = lines((1, 0), P)
        r, odd = divmod(len(w), 2)
        assert "".join(kind(V[j+1]) for j in range(r+odd)) == w[::2]
        assert "".join(kind(H[j+1]) for j in range(r)) == w[1::2]
        if i < 4:
            assert pos == (r+1, r+odd)
    for ss, z, c, g, *parts in EXCEPTIONS:
        for i in (0, 1, 6) if z.endswith("+") else (0,):
            for j in (0, 3) if z == "1421+" else (0,):
                rows = [t for t in PAIRS if t[0] == z]
                row = rows[int(i > 0 and len(rows) > 1)]
                P = "".join(parts).replace("W", "UR"*i).replace("Z", "RU"*i)
                P = P.replace("F", WALKS["eeee"]*j)
                B = "".join(row[2:-2] if len(rows) > 1 else row[2:-1])
                B = B.replace("O^(i+1)", "O"*(i+1)).replace("O^i", "O"*i)
                B = B.replace("E^(2j+1)", "E"*(2*j+1))
                first, pairs, end = shape(int(ss), int(c), g, len(B), P)
                assert first == row[1] and sorted(pairs) == sorted(B)
                assert end == row[-2 if len(rows) > 1 else -1]


if __name__ == "__main__":
    verify_tables()
    for C in product(range(1, 6), range(1, 9), range(1, 6), range(1, 7)):
        for s in range(3):
            plan = construct(C, s)
            assert plan is not None, (C, s)
            distribution(C, s, plan)
    for u, v, x, y in product(range(1, 5), repeat=4):
        A = [1]*u + [6]*v
        B = [7]*x + [2]*y
        for s in (0, 1, 2, 7, 8):
            label(A, B, s, u)
    label([1, 4, 5, 8], [2, 2, 3, 3], 0, 0)
    print("Grid walks, completion rules and prescribed central zero checked")
