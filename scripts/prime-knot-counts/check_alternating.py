#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# ///
"""Check the statements on alternating knots in workbook/prime-knot-counts.md. Takes about 20 seconds.

usage: check_alternating.py [--plantri PATH]

Needs plantri 5.5 (https://users.cecs.anu.edu.au/~bdm/plantri/). A projection is a list `al` of
darts: dart 4c+i is the i-th end at crossing c, in cyclic order, and al[d] is the other end of the
edge. The crossings are alternating, so they need not be stored. Mirror images are not distinguished.
"""

import argparse
import subprocess
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor

# Prime alternating knots (OEIS A002864) and two-bridge knots (A018240), from 3 crossings on.
ALTERNATING = [1, 1, 2, 3, 7, 18, 41, 123]
TWO_BRIDGE = [1, 1, 2, 3, 7, 12, 24, 45]
# Twice the coefficients of the h-tangles in check_growth.py, for 2 to 8 crossings.
ROOTED_CLASSES = [2, 2, 6, 18, 42, 202, 692]
PLANTRI = "plantri"


def quads(E):
    out = subprocess.run([PLANTRI, "-qc2m2", str(E + 2)], capture_output=True).stdout
    i = 15
    while i < len(out):
        n = out[i]
        i += 1
        nb = []
        for v in range(n):
            l = []
            while out[i]:
                l.append(out[i] - 1)
                i += 1
            i += 1
            nb.append(l)
        yield nb


def medial(nb):
    # faces of the quadrangulation = crossings. darts of crossing f: its 4 boundary edges in cyclic order. returns alpha on darts 4f+i
    pos = [{w: i for i, w in enumerate(l)} for l in nb]
    face = {}
    F = 0
    for v in range(len(nb)):
        for w in nb[v]:
            if (v, w) in face:
                continue
            a, b = v, w
            for i in range(4):
                face[(a, b)] = 4 * F + i
                l = nb[b]
                c = l[(pos[b][a] + 1) % len(l)]
                a, b = b, c
            assert (a, b) == (v, w)
            F += 1
    al = [0] * (4 * F)
    for (a, b), d in face.items():
        al[d] = face[(b, a)]
    return al


def ncomp1(al):
    d = 0
    c = 0
    while True:
        d = al[d ^ 2]
        c += 1  # opposite dart then across the edge   (i -> i+2 is xor 2)
        if d == 0:
            break
    return c == len(al) // 2


def code(al, start, s):
    n = len(al) // 4
    num = {start >> 2: 0}
    order = [start]
    out = []
    i = 0
    while i < len(order):
        e = order[i]
        v = e >> 2
        j0 = e & 3
        for j in range(4):
            d = al[4 * v + ((j0 + s * j) & 3)]
            w = d >> 2
            if w not in num:
                num[w] = len(order)
                order.append(d)
            # record vertex and the relative dart
            k = num[w]
            e2 = order[k] & 3
            out.append(4 * k + (((d & 3) - e2) * s & 3))
        i += 1
    return tuple(out)


def flypes(al, root=None):
    """all diagrams obtained by one flype; root = vertex kept outside (or None)"""
    n = len(al) // 4
    # faces: corner (v,i) between darts i and i+1 ; walk
    fid = {}
    faces = []
    # face to the left when leaving along dart d : next dart = al[d] rotated by -1
    for d in range(4 * n):
        if d in fid:
            continue
        cyc = []
        e = d
        while e not in fid:
            fid[e] = len(faces)
            cyc.append(e)
            a = al[e]
            e = (a & ~3) | ((a - 1) & 3)
        faces.append(cyc)
    # edge e (dart d) separates fid[d] and fid[al[d]]
    res = []
    for c in range(n):
        if c == root:
            continue
        for i in range(4):
            SE = 4 * c + i
            NE = 4 * c + ((i + 1) & 3)
            NW = 4 * c + ((i + 2) & 3)
            SW = 4 * c + ((i + 3) & 3)
            # faces: T = face containing corner NE-NW, B = corner SW-SE.
            T = {fid[NE], fid[al[NE]]} & {fid[NW], fid[al[NW]]}
            B = {fid[SE], fid[al[SE]]} & {fid[SW], fid[al[SW]]}
            R = {fid[SE], fid[al[SE]]} & {fid[NE], fid[al[NE]]}
            for t in T:
                for b in B:
                    if t == b:
                        continue
                    # shared faces r: edges f1 on t|r, f2 on b|r
                    m1 = defaultdict(list)
                    m2 = defaultdict(list)
                    for d in faces[t]:
                        m1[fid[al[d]]].append(d)
                    for d in faces[b]:
                        m2[fid[al[d]]].append(d)
                    for r in m1:
                        if r in m2:
                            for f1 in m1[r]:
                                for f2 in m2[r]:
                                    x = flype(al, c, NE, SE, NW, SW, f1, f2, root)
                                    if x:
                                        res.append(x)
    return res


def flype(al, c, NE, SE, NW, SW, f1, f2, root):
    E = lambda d: min(d, al[d])
    cut = {E(NE), E(SE), E(f1), E(f2)}
    if len(cut) < 4 or E(NW) in cut or E(SW) in cut:
        return None
    # component of the diagram minus c and cut edges, starting at P side of NE
    p1 = al[NE]
    p2 = al[SE]
    seen = {p1 >> 2}
    st = [p1 >> 2]
    if c in seen:
        return None
    while st:
        v = st.pop()
        for d in range(4 * v, 4 * v + 4):
            if E(d) in cut:
                continue
            w = al[d] >> 2
            if w == c:
                return None
            if w not in seen:
                seen.add(w)
                st.append(w)
    if (p2 >> 2) not in seen or root in seen:
        return None
    a = f1 if (f1 >> 2) in seen else al[f1]
    b = f2 if (f2 >> 2) in seen else al[f2]
    if (a >> 2) not in seen or (b >> 2) not in seen:
        return None
    o3 = al[a]
    o4 = al[b]
    if (o3 >> 2) in seen or (o4 >> 2) in seen:
        return None
    if o3 >> 2 == c or o4 >> 2 == c:
        return None
    x1 = al[NW]
    x2 = al[SW]
    if (x1 >> 2) in seen or (x2 >> 2) in seen:
        return None
    # reflect P: dart i -> -i for vertices in P
    rf = lambda d: (d & ~3) | ((-(d & 3)) & 3) if (d >> 2) in seen else d
    new = list(al)
    for v in seen:
        for d in range(4 * v, 4 * v + 4):
            new[rf(d)] = rf(al[d])

    def join(p, q):
        new[p] = q
        new[q] = p

    join(x1, rf(p2))
    join(x2, rf(p1))
    join(rf(b), NW)
    join(rf(a), SW)
    join(NE, o3)
    join(SE, o4)
    return new


def classes(items, codef, root):
    """items: diagrams; group by flypes. returns dict code->class id"""
    cid = {}
    k = 0
    for al in items:
        c = codef(al)
        if c in cid:
            continue
        cid[c] = k
        st = [al]
        while st:
            x = st.pop()
            for y in flypes(x, root):
                cy = codef(y)
                if cy not in cid:
                    cid[cy] = k
                    st.append(y)
        k += 1
    return cid, k


def allcode(al):
    return min(code(al, d, s) for d in range(len(al)) for s in (1, -1))


def tait(al):
    # plane graph: vertices = faces of one colour, edges = crossings. rotation system by darts (c,0/1)
    n = len(al) // 4
    fid = {}
    nf = 0
    for d in range(4 * n):
        if d in fid:
            continue
        e = d
        while e not in fid:
            fid[e] = nf
            a = al[e]
            e = (a & ~3) | ((a - 1) & 3)
        nf += 1
    # corner between dart i and i+1: face to the left of leaving dart i  -> fid[4c+i] or right? take face containing both
    adj = defaultdict(set)
    for d in range(4 * n):
        adj[fid[d]].add(fid[al[d]])
        adj[fid[al[d]]].add(fid[d])
    col = {0: 0}
    st = [0]
    while st:
        f = st.pop()
        for g in adj[f]:
            if g not in col:
                col[g] = 1 - col[f]
                st.append(g)
            assert col[g] != col[f]
    ends = [[], []]
    for c in range(n):
        cor = []
        for i in range(4):
            s = {fid[4 * c + i], fid[al[4 * c + i]]} & {
                fid[4 * c + (i + 1) % 4],
                fid[al[4 * c + (i + 1) % 4]],
            }
            cor.append(s)
        for k in (0, 1):
            pr = []
            for i in range(4):
                t = [f for f in cor[i] if col[f] == k]
                if t:
                    pr.append(t[0])
            assert len(pr) == 2, (cor, pr)
            ends[k].append(tuple(pr))
    return ends  # ends[0] = graph G, ends[1] = dual, same edge indices


def legs(al):
    """merge legs. returns (dict edge-> (kind list)), each leg = list of (op, edge) ; or None for two-bridge"""
    ends = tait(al)
    n = len(al) // 4
    L = {e: [("1", e)] for e in range(n)}
    alive = set(range(n))
    # current graphs: contraction bookkeeping done via union-find-free relabel
    G = [dict(enumerate(ends[0])), dict(enumerate(ends[1]))]

    def bridges(g, u, v, skip):
        # number of components of edges of g - {u,v}, ignoring edges in skip and direct u-v edges counted each as one
        par = {}

        def f(x):
            while par[x] != x:
                x = par[x]
            return x

        direct = 0
        for e, (a, b) in g.items():
            if e in skip:
                continue
            if {a, b} == {u, v}:
                direct += 1
                continue
            for x in (a, b):
                par.setdefault(x, x)
            if a not in (u, v) and b not in (u, v):
                par[f(a)] = f(b)
        return len({f(x) for x in par if x not in (u, v)}), direct

    ch = True
    while ch:
        ch = False
        for k in (0, 1):
            g = G[k]
            h = G[1 - k]
            cl = defaultdict(list)
            for e, (a, b) in g.items():
                cl[frozenset((a, b))].append(e)
            for uv, es in cl.items():
                if len(es) < 2:
                    continue
                if len(uv) == 1:
                    return None
                comp = [e for e in es if len(L[e]) > 1]
                if len(es) == len(g) and len(comp) <= 2:
                    return None
                if len(comp) > 1:
                    continue
                u, v = tuple(uv)
                b, _ = bridges(g, u, v, set(es))
                if b != 1:
                    continue
                # merge: parallel in g = series in h
                keep = comp[0] if comp else es[0]
                for e in es:
                    if e == keep:
                        continue
                    L[keep] = L[keep] + [("ps"[k], e)]
                    del g[e]
                    a2, b2 = h.pop(e)
                    # contract e in h
                    for x in h:
                        h[x] = tuple(a2 if y == b2 else y for y in h[x])
                    del L[e]
                ch = True
                break
            if ch:
                break
    if len(G[0]) <= 2:
        return None
    return L, G


def node_info(G, e):
    """sum node at which leg e hangs: 0/1 = parallel class in G[0]/G[1], None = polyhedral"""
    where = []
    for k in (0, 1):
        g = G[k]
        u, v = g[e]
        par = {}
        dirn = 0

        def f(x):
            while par[x] != x:
                x = par[x]
            return x

        for e2, (a, b) in g.items():
            if e2 == e:
                continue
            if {a, b} == {u, v}:
                dirn += 1
                continue
            for x in (a, b):
                par.setdefault(x, x)
            if a not in (u, v) and b not in (u, v):
                par[f(a)] = f(b)
        if len({f(x) for x in par if x not in (u, v)}) + dirn >= 2:
            where.append(k)
    assert len(where) <= 1
    return where[0] if where else None


def ext(al, S):
    """external darts of the crossing set S in ccw order, or None if S is not a 4-ended disk"""
    out = [d for v in S for d in range(4 * v, 4 * v + 4) if (al[d] >> 2) not in S]
    if len(out) != 4:
        return None
    seen = {min(S)}
    st = [min(S)]
    while st:
        v = st.pop()
        for d in range(4 * v, 4 * v + 4):
            w = al[d] >> 2
            if w in S and w not in seen:
                seen.add(w)
                st.append(w)
    if seen != set(S):
        return None
    cyc = []
    d = out[0]
    while True:
        cyc.append(d)
        e = (d & ~3) | ((d + 1) & 3)
        while (al[e] >> 2) in S:
            a = al[e]
            e = (a & ~3) | ((a + 1) & 3)
        d = e
        if d == out[0]:
            break
        if len(cyc) > 4:
            return None
    return cyc if len(cyc) == 4 else None


def insert(al, S, i):
    """new crossing next to S, across the external edges i and i+1"""
    x = ext(al, S)
    n = len(al) // 4
    new = list(al) + [0] * 4
    p, q = x[i], x[i + 1]
    P, Q = al[p], al[q]

    # ccw around the new crossing: towards p , (outside of p) ... S has p then q ccw, so seen from the crossing: q, p on the S side
    def j(a, b):
        new[a] = b
        new[b] = a

    X = 4 * n
    j(X, q)
    j(X + 1, p)
    j(X + 2, P)
    j(X + 3, Q)
    # planar order around the crossing: q-side in, p-side in, then out over p, then out over q
    return new


def genus0(al):
    n = len(al) // 4
    seen = set()
    f = 0
    for d in range(4 * n):
        if d in seen:
            continue
        f += 1
        e = d
        while e not in seen:
            seen.add(e)
            a = al[e]
            e = (a & ~3) | ((a - 1) & 3)
    return n - 2 * n + f == 2


def orbit(al):
    c0 = allcode(al)
    seen = {c0}
    st = [al]
    while st:
        x = st.pop()
        yield x
        for y in flypes(x, -1):
            c = allcode(y)
            if c not in seen:
                seen.add(c)
                st.append(y)


def key(al):
    return min(allcode(x) for x in orbit(al))


def projections(E, plantri):
    global PLANTRI
    PLANTRI = plantri
    return [m for m in map(medial, quads(E)) if ncomp1(m)]


def count_rooted(E, plantri):
    """Diagrams with a marked crossing, up to flypes that leave this crossing alone."""
    total, seen = 0, set()
    for al in projections(E, plantri):
        for d in range(len(al)):
            for s in (1, -1):
                c = code(al, d, s)  # the code is itself a list of darts, with the mark at dart 0
                if c in seen:
                    continue
                total += 1
                seen.add(c)
                todo = [c]
                while todo:
                    for y in flypes(list(todo.pop()), 0):
                        cy = code(y, 0, 1)
                        if cy not in seen:
                            seen.add(cy)
                            todo.append(cy)
    return total


def check_injection(E, plantri):
    """Lengthen the largest leg of every knot that is not two-bridge, and compare the results."""
    classes, done = {}, set()
    for al in projections(E, plantri):
        if allcode(al) not in done:
            orb = list(orbit(al))
            codes = [allcode(x) for x in orb]
            done.update(codes)
            classes[min(codes)] = orb
    images, two_bridge = set(), 0
    for orb in classes.values():
        if legs(orb[0]) is None:
            two_bridge += 1
            continue
        for al in orb:  # look for a diagram in which the largest leg is in one piece
            L, G = legs(al)
            cand = [(l, node_info(G, e)) for e, l in L.items()]
            leg, node = max((c for c in cand if len(c[0]) > 1 or c[1] is None), key=lambda c: len(c[0]))
            S = {x for _, x in leg}
            if ext(al, S) is None:
                continue
            if node is not None:  # the leg hangs at a sum: insert below a root crossing
                i = len(leg) - 1
                while i > 0 and leg[i][0] == leg[-1][0]:
                    i -= 1
                top = [x for _, x in leg[i + 1 :]] + ([leg[0][1]] if i == 0 else [])
                top = [x for x in top if ext(al, S - {x}) is not None]
                if not top:
                    continue
                S = S - {top[0]}
            ends = ext(al, S)
            d = al[ends[0]]  # follow the knot outside S
            while (d >> 2) not in S:
                d = al[d ^ 2]
            j = ends.index(d)
            new = [insert(al, S, i) for i in (0, 1) if j == 2 or i == (0 if j == 1 else 1)]
            new = [y for y in new if ncomp1(y)]
            assert len(new) == 1 and genus0(new[0])
            break
        else:
            raise AssertionError("no diagram with the leg in one piece")
        L, G = legs(new[0])
        sizes = sorted(len(l) for e, l in L.items() if len(l) > 1 or node_info(G, e) is None)
        assert sizes[-1] == len(leg) + 1 and sizes[-2:-1] != sizes[-1:]
        image = min(allcode(x) for x in orbit(new[0]))
        assert image not in images
        images.add(image)
    return len(classes), two_bridge, len(images)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--plantri", default="plantri")
    plantri = parser.parse_args().plantri
    with ProcessPoolExecutor(8) as pool:
        inj = {E: pool.submit(check_injection, E, plantri) for E in range(10, 2, -1)}
        rooted = {E: pool.submit(count_rooted, E, plantri) for E in range(9, 2, -1)}
        for E in sorted(inj):
            knots, two, images = inj[E].result()
            assert (knots, two) == (ALTERNATING[E - 3], TWO_BRIDGE[E - 3]) and images == knots - two
            print(f"{E} crossings: {knots} alternating knots, {two} two-bridge, {images} distinct images")
        assert [rooted[E].result() for E in sorted(rooted)] == ROOTED_CLASSES
        print("marked diagrams up to flypes:", ROOTED_CLASSES)


if __name__ == "__main__":
    main()
