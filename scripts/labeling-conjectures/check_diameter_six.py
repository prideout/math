#!/usr/bin/env -S uv run --no-project
"""Check every certificate in workbook/graceful-diameter-six.md."""

from collections import Counter
from itertools import combinations, combinations_with_replacement as multisets
from pathlib import Path


# Number of children with odd and even leaf counts at a first-level vertex.
SIZES = dict(A=(2, 0), B=(1, 1), C=(0, 2), D=(0, 4), E=(1, 3),
             F=(2, 2), G=(2, 4), H=(1, 5), I=(1, 2), J=(1, 4),
             K=(3, 0), L=(1, 0))
NICE = {"o": "R", "eeee": "RRULUDRU", "eoooe": "RRULURR",
        "eeooee": "RUDRURULRU", "eooeeooe": "RRULURURDRUU",
        "eeeooeeoe": "RUDRURRULURLURR", "eeoeooe": "RRULUURDRUR"}
FLIP = str.maketrans("RULD", "URDL")


def target(n):
    return (n+1)//2, n//2


def read(path, x=0, y=0):
    """Return the sequence of parent indices and the final position."""
    indices = []
    for d in path:
        assert d in "RULD"
        indices.append(2*y if d in "RL" else 2*x-1)
        x += (d == "R") - (d == "L")
        y += (d == "U") - (d == "D")
    return indices, (x, y)


def places(path, r):
    """Map the steps of the first walk to indices in the second."""
    a, b = r, r+1
    slots = []
    for d in path:
        if d in "RD":
            slots.append(a)
            a += 2
        else:
            slots.append(b)
            b += 2
    return slots


def prefixes(w):
    pos = 0
    for piece in w.split(".")[:-1]:
        pos += len(piece)
        yield pos


def verify(row):
    flag, t, w, v, records = row
    r = 0 if flag == "+" else int(flag)
    first, second = w.replace(".", ""), v.replace(".", "")
    suppliers, end = read(first)
    assert end == target(len(t))
    assert set(suppliers) == set(range(len(t)))
    order = places(first, r)
    n = r + len(first)
    assert sorted(order) == list(range(r, n))
    uses, end = read(second)
    assert flag != "+" or end == target(n)
    c = Counter(uses)
    assert set(c) == set(range(n)) and set(c.values()) <= {1, 2}
    assert all(c[i] == 2 for i in range(r))
    for i, name in enumerate(t):
        needs = [c[j] for parent, j in zip(suppliers, order) if parent == i]
        assert (needs.count(1), needs.count(2)) == SIZES[name]

    if not records:
        # Dots mark aligned cuts. Store both repeatable pieces per owner.
        available = {}
        for a, b in zip(prefixes(w), prefixes(v), strict=True):
            _, (x, y) = read(first[:a])
            assert sorted(order[:a]) == list(range(r, r+a))
            assert read(second[:b])[1] == target(r+a)
            assert Counter(uses[:b]) == Counter({i: c[i] for i in range(r+a)})
            for i in (2*y, 2*x-1):
                available.setdefault(i, (a, b))
        for i in range(len(t)):
            a, b = available[i]
            for k, piece in [(1, "RU"), (2, "RRULUDRU")]:
                if (r+a) % 2:
                    piece = piece.translate(FLIP)
                records.append((i, a, b, piece))
        records.sort(key=lambda z: z[1:3])
        wanted = {(i, k) for i in range(len(t)) for k in (1, 2)}
    else:
        assert "." not in w+v
        wanted = {(i, 2 if name in "CD" else 1)
                  for i, name in enumerate(t) if name != "L"}

    last = (0, 0)
    for i, a, b, piece in records:
        assert last[0] <= a <= len(first) and last[1] <= b <= len(second)
        last = (a, b)
        _, (x, y) = read(first[:a])
        assert i in (2*y, 2*x-1)
        _, (x, y) = read(second[:b])
        added, (X, Y) = read(piece, x, y)
        k = X-x
        assert Y-y == k and k in (1, 2)
        wanted.remove((i, k))

        # Polynomial coefficients. Subtraction here must keep negative terms.
        before = Counter({j: c[j] for j in list(range(r)) + order[:a]})
        before.subtract(uses[:b])
        delta = Counter(added)
        extra = places(first[:a] + "RL"*k, r)[a:]
        delta.subtract({j: k for j in extra})
        test = before.copy()
        test.subtract({j+2*k: v for j, v in before.items()})
        assert delta == test, (row, i, delta, test)
    assert not wanted


def key(flag, t):
    return flag + "".join(sorted(t))


def certificates():
    rows = {}
    source = Path(__file__).with_name("diameter_six.txt")
    for line in source.read_text().splitlines():
        if not line.strip():
            continue
        tag, w, v, *extras = line.split()
        records = []
        for mark in extras:
            i, a, b, piece = mark.split(":")
            records.append((int(i), int(a), int(b), piece))
        flag, t = tag[0], tag[1:]
        row = flag, t, w, v, records
        verify(row)
        assert key(flag, t) not in rows
        rows[key(flag, t)] = row

    wanted = set()
    for choice in multisets("ABCDE", 4):
        t = "".join(choice)
        if t in ("CCCD", "CDDD"):
            continue  # all-even case, or one C is replaced by F
        if t == "AACD":
            flags = "13"
        elif t == "BBCC" or sum(t.count(q) for q in "BE") % 2:
            flags = "0123"
        else:
            flags = "+"
        wanted.update(flag+t for flag in flags)
    wanted.update(("+CCDF", "+DDDF", "+ACCF", "+CCCG", "+AADF", "+ACDG",
                   "2AABG", "2AAAH", "+AACDI", "+AACDJ", "+AACDK",
                   "0AACDL", "2AACDL"))
    assert set(rows) == wanted, set(rows) ^ wanted
    for w, path in NICE.items():
        use, end = read(path)
        assert end == target(len(w))
        assert Counter(use) == Counter({i: 1+(s == "e")
                                        for i, s in enumerate(w)})
    return rows


# A plan lists the first-level groups in order, then the two walks.
# Each group (p, q) contains p children with odd counts, q with even counts.


def join(left, right):
    """Compose two plans. A terminal plan goes last."""
    a, w, v = left
    b, u, s = right
    if len(a) % 2:
        u = u.translate(FLIP)
    if len(w) % 2:
        s = s.translate(FLIP)
    return a+b, w+u, v+s


def expand(row, blocks):
    _, names, w, v, records = row
    pools = list(blocks)
    groups = []
    for name in names:
        take = next(i for i, (code, _) in enumerate(pools) if code == name)
        groups.append(pools.pop(take)[1])
    assert not pools
    extra = {}
    for i, ((p, q), name) in enumerate(zip(groups, names)):
        a, b = SIZES[name]
        assert p >= a and q >= b and (p-a) % 2 == (q-b) % 4 == 0
        extra[i, 1], extra[i, 2] = (p-a)//2, (q-b)//4
    w, v = w.replace(".", ""), v.replace(".", "")
    for i, a, b, piece in reversed(records):
        k = 1 if len(piece) == 2 else 2
        j = extra.pop((i, k))
        loop = "UD" if i % 2 else "RL"
        w = w[:a] + loop*(j*k) + w[a:]
        v = v[:b] + piece*j + v[b:]
    assert not any(extra.values())
    return groups, w, v


def complete(n):
    """A terminal walk for a single run of positive even counts."""
    steps = ("RU"*n)[:n]
    return steps + steps[::-1].translate(str.maketrans("RU", "LD"))


def ordinary(groups):
    """Order all odd-sized groups, leaving fewer than four e's."""
    order = []
    pieces = []
    bins = [[] for _ in range(4)]
    ends = []
    tail = 0
    for p, q in groups:
        assert (p+q) % 2
        if p == 0:
            ends.append((p, q))
            tail += q
        else:
            bins[q % 4].append((p, q))

    def extend(group, a, b):
        p, q = group
        assert p >= a and q >= b and (q-b) % 4 == 0
        pieces.extend(["o"]*(p-a) + ["eeee"]*((q-b)//4))

    def pair(i, j, middle, left=0):
        nonlocal tail
        a, b = bins[i].pop(), bins[j].pop()
        order.extend([a, b])
        extend(a, 1+i % 2, i)
        pieces.append(middle)
        extend(b, 1+j % 2, j)
        if left > 0:
            pieces.append("o")
        elif left < 0:
            tail += 1

    for g in bins[0]:
        order.append(g)
        extend(g, 0, 0)
    for i, w in [(1, "eoooe"), (2, "eeooee"), (3, "eeeooeeoe")]:
        while len(bins[i]) >= 2:
            pair(i, i, w, i % 2)
    if bins[1] and bins[3]:
        pair(1, 3, "eooeeooe")
    if bins[1] and bins[2]:
        pair(1, 2, "eoooe", -1)
    if bins[2] and bins[3]:
        pair(2, 3, "eeoeooe", -1)
    assert sum(map(len, bins[1:])) <= 1
    for p, q in bins[1]+bins[2]+bins[3]:
        order.append((p, q))
        pieces.extend(["o"]*p)
        tail += q
    order.extend(ends)
    first = []
    for i, (p, q) in enumerate(order):
        path = "RL"*((p+q)//2) + "R"
        first.append(path.translate(FLIP) if i % 2 else path)
    first = "".join(first)
    pieces.extend(["eeee"]*(tail//4))
    path = []
    rank = 0
    for piece in pieces:
        w = NICE[piece]
        path.append(w.translate(FLIP) if rank % 2 else w)
        rank += len(piece)
    assert len(first) == rank + tail % 4
    return (order, first, "".join(path)), tail % 4


def finish(plan, r, end):
    """Join an ordinary part to a plan taking r pending e's."""
    order, w, v = plan
    more, u, s = end
    if len(order) % 2:
        u = u.translate(FLIP)
    if (len(w)-r) % 2:
        s = s.translate(FLIP)
    return order + more, w+u, v+s


def done(groups):
    base, r = ordinary(groups)
    return finish(base, r, ([], "", complete(r)))


def code(g):
    p, q = g
    if p % 2:
        return "B" if q % 4 == 1 else "E"
    if q % 4:
        return "C"
    return "A" if p else "D"


def four(rows, blocks, others):
    """The final four even-sized groups and all remaining odd ones."""
    def tag():
        return "".join(sorted(t for t, _ in blocks))

    def start():
        return join(expand(rows["+"+tag()], blocks), done(others))

    def end():
        plan, r = ordinary(others)
        return finish(plan, r, expand(rows[str(r)+tag()], blocks))

    base = tag()
    if "+"+base in rows and base != "ACCC":
        return start()
    residue = sum(q for _, q in others) % 2
    if base == "AAAB" and sum(g[1] for _, g in blocks) > 1:
        _, r = ordinary(others)
        if r != 2:
            return end()
        for i, (name, g) in enumerate(blocks):
            if g[1] >= 4:
                blocks[i] = ("G" if name == "A" else "H", g)
                return end()
    if base not in ("ACCC", "AACD", "CCCD", "CDDD"):
        return end()
    for i, (name, g) in enumerate(blocks):
        if name == "C" and g[0]:
            blocks[i] = ("F", g)
            return start()
        if name == "A" and g[1]:
            blocks[i] = ("G", g)
            return start()
    if base in ("CCCD", "CDDD"):
        w = "RRULUDRU"
        for i, (_, (p, q)) in enumerate(blocks):
            assert p == 0
            j = read(w)[0].index(i)
            w = w[:j] + ("UD" if i % 2 else "RL")*(q//2-1) + w[j:]
        plan, r = ordinary(others)
        last = [g for _, g in blocks], w, complete(len(w)+r)
        return finish(plan, r, last)
    if base == "ACCC":
        return start()
    assert base == "AACD"
    if residue:
        return end()
    i = next(i for i, (p, _) in enumerate(others) if p % 2)
    p, q = g = others.pop(i)
    if q:
        name = "I" if q % 4 else "J"
    else:
        name = "K" if p >= 3 else "L"
    blocks.append((name, g))
    return end() if name == "L" else start()


def plan_for(rows, groups):
    odd = [g for g in groups if sum(g) % 2]
    even = [(code(g), g) for g in groups if sum(g) % 2 == 0]
    assert len(odd) % 2 and len(even) % 4 == 0
    prefix = [], "", ""
    while len(even) >= 8:
        for selection in combinations(range(8), 4):
            group = [even[i] for i in selection]
            tag = key("+", [c for c, _ in group])
            if tag in rows and tag != "+ACCC":
                prefix = join(prefix, expand(rows[tag], group))
                for i in reversed(selection):
                    even.pop(i)
                break
        else:
            raise AssertionError("No first block")
    rest = four(rows, even, odd) if even else done(odd)
    return join(prefix, rest)


def excursion(earlier):
    """Extra leaf counts in first-walk order. Return moves in global axes."""
    assert all(n >= 0 and n % 2 == 0 for n in earlier)
    amounts = [n//2 for n in reversed(earlier)]
    h, v = amounts[::2], [0] + amounts[1::2]
    A = max((i for i, n in enumerate(v) if n), default=0)
    B = max((j for j, n in enumerate(h) if n), default=0)
    # At a horizontal arrival, the column is fresh and conversely.
    start = 0, 0, ""
    best = {start: (h[0], 0)}
    previous = {}

    def path(last, a, b):
        trunk = []
        while last != start:
            trunk.append(last[2])
            last = previous[last]
        raw = (trunk[::-1] + list("L"*a + "R"*a + "D"*b + "U"*b)
               + ["R" if d == "L" else "U" for d in trunk])
        outward = "".join(raw).translate(str.maketrans("RLUD", "LRDU"))
        slots, _ = read(outward)
        left = amounts[:]
        for d, q in zip(raw, slots):
            left[q] -= d in "LD"
        assert min(left) >= 0
        i = j = 0
        out = []
        for d in raw + [""]:
            for q, pair in [(2*j, "LR"), (2*i-1, "DU")]:
                if 0 <= q < len(left):
                    out.append(pair*left[q])
                    left[q] = 0
            out.append(d)
            i += (d == "L") - (d == "R")
            j += (d == "D") - (d == "U")
        assert not any(left)
        return "".join(out)

    for i in range(A+1):
        for j in range(B+1):
            for last in ("", "L", "D"):
                state = i, j, last
                if state not in best:
                    continue
                a, b = best[state]
                if a >= A-i and b >= B-j:
                    return path(state, A-i, B-j)
                if i < A and a:
                    nxt = i+1, j, "L"
                    if nxt not in best or best[nxt][0] < a-1:
                        best[nxt] = a-1, v[i+1]
                        previous[nxt] = state
                if j < B and b:
                    nxt = i, j+1, "D"
                    if nxt not in best or best[nxt][1] < b-1:
                        best[nxt] = h[j+1], b-1
                        previous[nxt] = state
    return None


def label(branches, rows, earlier=None):
    """Return edges, or None if the sufficient excursion test fails.

    Branches list positive counts. Optional earlier leaves are specified
    in the resulting first-walk order, as in the excursion lemma.
    """
    groups = []
    pools = {}
    for branch in branches:
        assert branch and min(branch) > 0
        odd = [s for s in branch if s % 2]
        even = [s for s in branch if not s % 2]
        group = len(odd), len(even)
        groups.append(group)
        pools.setdefault(group, []).append({1: odd, 2: even})
    order, w, v = plan_for(rows, groups)
    assert Counter(groups) == Counter(order)
    pending = [pools[g].pop() for g in order]
    m = sum(1+len(b)+sum(b) for b in branches)
    if earlier is None:
        earlier = [0]*len(order)
    assert len(earlier) == len(order)
    m += sum(earlier)
    k = len(order)//2
    centers = [m-i//2 if i % 2 == 0 else (i+1)//2
               for i in range(len(order))]
    edges = [(0, x) for x in centers]
    a = l = k+1
    b = h = m-k-1

    def take(d):
        """Remove actual label and length endpoints."""
        nonlocal a, b, l, h
        x, y = a-l, m-a-h
        parent = x if d in "UD" else m-y
        z = a if d in "RD" else b
        length = h if d in "RU" else l
        assert abs(parent-z) == length
        edges.append((parent, z))
        a += d in "RD"
        b -= d in "LU"
        h -= d in "RU"
        l += d in "DL"
        return parent, z

    children = {}
    uses = Counter(read(v)[0])
    assert set(uses) == set(range(len(w)))
    for d, i, j in zip(w, read(w)[0], places(w, 0), strict=True):
        parent, z = take(d)
        assert parent == centers[i]
        children[j] = z, pending[i][uses[j]].pop()
    assert all(not pool[1] and not pool[2] for pool in pending)
    assert (a-l, m-a-h) == (k+1, k)

    detour = excursion(earlier)
    if detour is None:
        return None
    for d in detour:
        take(d)
    assert (a-l, m-a-h) == (k+1, k)
    for d, i in zip(v.translate(FLIP), read(v)[0]):
        z, size = children[i]
        loop = "UD" if d in "UD" else "RL"
        for move in loop*((size-uses[i])//2)+d:
            parent, _ = take(move)
            assert parent == z
        children[i] = z, uses[i]
    assert a == b+1 and l == h+1
    assert sorted(v for _, v in edges) == list(range(1, m+1))
    assert sorted(abs(u-v) for u, v in edges) == list(range(1, m+1))

    adj = {}
    for x, y in edges:
        adj.setdefault(x, []).append(y)
    assert [sum(y not in adj for y in adj[x]) for x in centers] == earlier
    actual = [sorted(len(adj[y]) for y in adj[x] if y in adj)
              for x in adj[0]]
    assert sorted(actual) == sorted(sorted(b) for b in branches)
    return edges


def check():
    rows = certificates()
    examples = [
        [[1], [2, 5, 4], [6, 4, 3], [1, 2, 3], [1, 7, 8, 9, 3]],
        [[1, 1], [3, 5], [4, 6], [2, 8, 4, 2], [5]],
    ]
    for b in ([1], [1, 1, 1], [2, 4, 1], [4, 2, 1, 8, 6], [2], [4]*3):
        examples.append([[1]*4, [5]*6, [2]*6, [4]*8, b])
    for branches in examples:
        label(branches, rows)

    # Small sanity checks of the constructor, independent of the proof.
    tested = 0
    ordinary = [[1], [1, 3, 5], [1, 2, 6], [1, 2, 4, 6, 8],
                [2], [2]*3, [3, 2, 8], [2]*5]
    for t in multisets("ABCDE", 4):
        groups = [SIZES[c] for c in t]
        for large in (False, True):
            extra = [([3]*(p+2*large) + [6]*(q+4*large)) for p, q in groups]
            pure = [[7]*(p*3) + [8]*(q*5) for p, q in groups]
            for b in ordinary[:6]:
                label(extra + [b], rows)
                tested += 1
            label(extra + pure + ordinary[1:], rows)
            label(pure + ordinary[2:7], rows)
            tested += 2
    for t in range(6):
        assert label(examples[1], rows, [0]*(5-t)+[4]*t)
    assert label(examples[1], rows, [6, 0, 2, 4, 4])
    assert label(examples[1], rows, [6, 0, 0, 0, 0]) is None
    tested += 7
    print(f"Verified {len(rows)} certificates and "
          f"{tested+len(examples)} constructed tree labelings")


if __name__ == "__main__":
    check()
