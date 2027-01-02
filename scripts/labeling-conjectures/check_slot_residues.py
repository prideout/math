#!/usr/bin/env -S uv run --no-project
"""Construct the placements in graceful-slot-residues.md and audit the proof."""

from collections import Counter
from functools import cache, reduce
from itertools import product
from operator import xor
from pathlib import Path

from check_slots import append, check, columns


# Strings list extra positions. The last digit can absorb extra pairs.
SHORT = ("012", "014", "022", "025", "033", "056", "066", "077")
LONG = ("02225", "02233", "02566", "06669", "06677")
PREFIXES = SHORT + LONG


def possible(counts):
    """Counts are positive throughout."""
    assert min(counts) >= 1
    return len({sum(c-1 for c in counts[i::4]) % 2 for i in range(4)}) == 1


def positions(word):
    return list(map(int, word))


def residue(word):
    return reduce(xor, positions(word)) % 4


def pair_slots(word):
    return {int(word[i])-1 for i in range(2, len(word), 2)}


def kept(word, b, g):
    """Return c,d. A negative g means close, with c=d=b."""
    if g < 0:
        assert b % 4 == residue(word)
        return b, b
    assert b % 4 != residue(word)
    c = b+g
    d = c-(c-(residue(word) ^ b ^ c)) % 4
    assert c-3 <= d < c
    return c, d


def exception(word, b, g):
    if g < 0:
        return None
    name = word+str(b)+str(b+g)
    if b+g < 10 and name in PREFIXES:
        return name


def expected():
    """All seeds needed before extending b, g or the paired counts."""
    for kind in ("P", "Z", *PREFIXES):
        same = kind in ("P", "Z")
        word = "0" if same else kind
        m = int(word[-1])
        B = (range(1 if kind == "P" else 8, 24) if same
             else range(m, m+6))
        for b in B:
            start = int(not same and b == m)
            G = [-1] if b % 4 == residue(word) else range(start, 8)
            for g in G:
                if kind == "Z" or not exception(word, b, g):
                    yield kind, b, g


def signed_identity(prefix, fixed, inserted):
    """Check U + I = [0,p) + (U+p) with signed multiplicities."""
    U = Counter(prefix)
    U.subtract(fixed)
    p = len(inserted)
    left = U.copy()
    left.update(inserted)
    right = Counter(range(p))
    right.update({i+p: n for i, n in U.items()})
    assert left == right, (prefix, fixed, inserted)


def cuts_for_pairs(high, low, cuts, needed, limit):
    """Check order and the child identity at each of the pair cuts."""
    a = t = 0
    assert len(cuts) == len(needed)
    assert {j for j, _, _ in cuts} == needed
    for j, r, s in cuts:
        assert a <= r <= limit and t <= s <= len(low)
        a, t = r, s
        signed_identity(columns(high[:a], low[:t]), [],
                        [2*a-j, 2*t+1+j])


def test_seed(key, data):
    kind, b, g = key
    q, high, low, left, right, pairs = data
    one = kind in ("P", "Z")
    word = "0" if one else kind
    c, d = kept(word, b, g)
    w = d+1-q
    assert w >= 0 and len(high) == w+len(low)-(kind == "Z")
    if kind == "P":
        assert q >= (1 if b < 8 else 2 if b < 12 else 6)
    elif kind == "Z":
        assert q >= 3
    else:
        assert q == 1
    assert q <= b and len(low) == (len(word)+1)//2
    assert bool(left) == (one and b >= 16)
    assert bool(right) == (g >= 4)
    end = len(high)
    if right:
        assert 0 <= right[0] <= end
    if left:
        assert 0 <= left[0] <= (right[0] if right else end)
    cuts_for_pairs(high, low, pairs, pair_slots(word),
                   right[0] if right else end)

    # Signed correction to the two ordinary intervals, before b,c,d.
    f, h = Counter(), Counter()
    if kind == "Z":
        h[-q-1] += 1
        h[low[0]-1] -= 1
    else:
        f.update(j-q for j in positions(word))
        h.subtract(columns([], low))
    f.subtract(low)
    J, Z = Counter(range(w)), Counter(range(w+2*len(low)))
    if kind == "Z":
        Z = Counter(range(w))
    J.update(f)
    Z.update(h)
    J.update([b-q, c-q])
    J[d-q] -= 1
    child = columns(high, [])
    assert Counter(high) == J and Counter(child) == Z
    for cut in (left, right):
        if not cut:
            continue
        r, block = cut
        assert len(block) == 4
        a, z = f.copy(), h.copy()
        if cut is left:
            # Add the partner so both entries of the special row cancel.
            if kind == "Z":
                i = child[:r].index(-q-1)
                a[high[i]] += 1
            else:
                i = high[:r].index(-q)
                z[child[i]] += 1
        else:
            a[b-q] += 1
        signed_identity(high[:r], a, block)
        signed_identity(child[:r], z, [2*y-j for y, j in enumerate(block, r)])


def integers(s):
    return [int(t) for t in s.split(",")]


def parse_cut(s):
    if s == "-":
        return None
    y, row = s.split(":")
    return int(y), integers(row)


@cache
def table():
    data = {}
    source = Path(__file__).with_name("slot_rows.txt")
    for line in source.read_text().splitlines():
        if not line:
            continue
        kind, b, g, q, high, low, s, t, *rest = line.split()
        key = kind, int(b), -1 if g == "-" else int(g)
        assert key not in data
        data[key] = (int(q), integers(high), integers(low),
                     parse_cut(s), parse_cut(t), list(map(integers, rest)))
        test_seed(key, data[key])
    assert set(data) == set(expected())
    assert len(data) == 700
    return data


# Offset A, high, low, cuts for the initial pieces with one child left open.
# The second 056 row already includes one extra pair at position 6.
CAPS = {
    "012": (-1, [0, -1, 0], [1], [(1, 1, 0)]),
    "014": (1, [-1, 2, 0, 0, 3], [1], [(3, 3, 1)]),
    "025": (3, [0, -1, 3, 2, 1, 4], [1], [(4, 3, 0)]),
    "033": (0, [0, 1, -1, 2], [2], [(2, 2, 0)]),
    "056": (3, [0, 1, 2, -1, 5, 4, 4], [3], []),
    "056+": (3, [0, 1, -1, 4, 5, 4, 2, 5], [3, 5], [(5, 6, 1)]),
    "077": (4, [0, 1, 2, -1, 5, 6, 3, 6], [4], [(6, 5, 1)]),
    "02225": (3, [0, 1, 1, 1, 2, 1, 4], [3, -1],
              [(1, 1, 0), (4, 3, 0)]),
    "02233": (0, [0, 1, 1, -1, 2], [1, 2], [(1, 1, 0), (2, 2, 0)]),
    "02566": (3, [0, 1, -1, 2, 5, 4, 3, 4], [1, 5],
              [(4, 5, 1), (5, 6, 1)]),
    "06669": (7, [0, 1, 2, -1, 5, 5, 6, 5, 4, 8, 7], [3, 5],
              [(5, 7, 1), (8, 8, 1)]),
    "06677": (4, [0, 1, 2, -1, 5, 5, 6, 4, 5], [3, 6],
              [(5, 7, 1), (6, 7, 1)]),
}


def test_caps():
    assert set(CAPS) == (set(PREFIXES)-{"022", "066"}) | {"056+"}
    for name, (A, high, low, cuts) in CAPS.items():
        word = name.rstrip("+")
        m = int(word[-1])
        extra = positions(word) + [6, 6]*(name == "056+")
        r = len(low)
        assert len(extra) == 2*r+1 and len(high) == m+r
        assert A % 4 == residue(word) and m-A in (2, 3)
        parents = Counter(range(m-1))
        parents.update(j-1 for j in extra)
        assert Counter(high+low) == parents
        assert sorted(columns(high, low)+[A+2*r]) == list(range(m+2*r+1))
        needed = set() if name == "056" else pair_slots(word)
        cuts_for_pairs(high, low, cuts, needed, len(high))


def insert_pairs(high, low, cuts, numbers):
    for j, a, t in reversed(cuts):
        n = numbers[j+1]
        high[a:a] = [j]*n
        low[t:t] = [j]*n


def extend(high, cut, n, special=None):
    if n == 0:
        return high
    r, word = cut
    ans = []
    for i, j in enumerate(high[:r]):
        if j == special:
            j -= 4*n
        elif 2*i-j == special:
            j += 4*n
        ans.append(j)
    for k in range(0, 4*n, 4):
        ans.extend(j+k for j in word)
    ans.extend(j+4*n for j in high[r:])
    return ans


def expand(kind, b, g, numbers):
    x = max(0, b//8-2) if kind in ("P", "Z") else 0
    y = max(0, g//4-1)
    q, H, L, left, right, cuts = table()[kind, b-8*x, g-4*y]
    high = extend(H[:], right, y)
    high = extend(high, left, x, -q-(kind == "Z"))
    low = L[:]
    insert_pairs(high, low, cuts, numbers)
    return q+4*x, high, low


def move(word, b, g, numbers):
    """Return the whole piece, starting at position 1."""
    m = int(word[-1])
    c, d = kept(word, b, g)
    if word != "0" and b < m+6:
        _, high, low = expand(word, b, g, numbers)
    elif word in ("0", "022", "066"):
        q, H, L = expand("P", b, g, {})
        high, low = list(range(q-1)), []
        if m:
            n = numbers[m]+1
            high[m-1:m-1] = [m-1]*n
            low = [m-1]*n
        high.extend(q-1+j for j in H)
        low.extend(q-1+j for j in L)
    else:
        key = word
        extra = numbers.copy()
        if word == "056" and extra[6]:
            key = "056+"
            extra[6] -= 1
        A, a, h, cuts = CAPS[key]
        high, low = a[:], h[:]
        insert_pairs(high, low, cuts, extra)
        q, H, L = expand("Z", b-A, g, {})
        assert q+A >= m
        high.extend(range(m-1, q+A-1))
        high.extend(q+A-1+j for j in H)
        low.extend(q+A-1+j for j in L)

    parents = Counter(range(d))
    parents.update(i-1 for i in positions(word)+[b, c])
    parents[d-1] -= 1
    parents.update({j-1: 2*n for j, n in numbers.items()})
    return check((high, low), d, parents), d


def prefix(counts):
    """Place complete moves. Return any unfinished move at the right end."""
    requests = [j for j, c in enumerate(counts) for _ in range(c-1)][::-1]
    out = [], []
    cursor = 0
    while requests:
        a = requests[-1]
        assert cursor <= a+1
        append(out, list(range(a+1-cursor)), [])
        cursor = a+1
        while len(requests) >= 2 and requests[-2] == a:
            requests.pop()
            requests.pop()
            append(out, [-1], [-1])
        if not requests or requests[-1] != a:
            continue
        requests.pop()
        word = "0"
        numbers = Counter()
        while True:
            m = int(word[-1])
            while len(requests) >= 2 and requests[-2] == a+m:
                assert requests[-1] == a+m
                requests.pop()
                requests.pop()
                numbers[m] += 1
            if not requests:
                return out, (a, word, numbers, None)
            b = requests.pop()-a
            assert b >= max(m, 1)
            if not requests and b % 4 != residue(word):
                return out, (a, word, numbers, b)
            g = -1 if b % 4 == residue(word) else requests.pop()-a-b
            other = exception(word, b, g)
            if not other:
                break
            word = other
        block, d = move(word, b, g, numbers)
        append(out, *block)
        cursor += d
        if g >= 0:
            requests.append(a+d)
    append(out, list(range(len(counts)-cursor)), [])
    return out, None


def assign(counts):
    """Use one list of extra requests and a cursor at the next baseline."""
    assert possible(counts)
    out, pending = prefix(counts)
    assert pending is None
    return check(out, len(counts), Counter(dict(enumerate(counts))))


def audit_residues():
    """The small cases in the child-residue bound."""
    def enough(h, l, p, k):
        residues = {z % 4 for z, j in zip(columns(h, l), h+l) if j == p}
        assert len(residues) >= k

    for word, b, g in table():
        if word[:3] not in ("022", "033"):
            continue
        m = int(word[2])
        for gap in ([g, g+4] if g >= 4 else [g]):
            for t, other in product(range(2), repeat=2):
                numbers = Counter({int(word[-1]): other, m: t})
                (high, low), _ = move(word, b, gap, numbers)
                enough(high, low, m-1, 2+t)
    for key in ("033", "02225", "02233", "056+"):
        m = int(key[2])
        _, H, L, cuts = CAPS[key]
        for t, other in product(range(2), repeat=2):
            high, low = H[:], L[:]
            numbers = Counter({int(key.rstrip("+")[-1]): other, m: t})
            insert_pairs(high, low, cuts, numbers)
            enough(high, low, m-1, 2+t)


def main():
    test_caps()
    audit_residues()
    tally = Counter(k if k in ("P", "Z") else "short"
                    for k, b, g in table())
    print(f"Verified {sum(tally.values())} rows {dict(tally)} "
          f"and {len(CAPS)} initial pieces.")
    cases = 0
    for kind, b, g in table():
        if kind in ("P", "Z"):
            continue
        for gap in [g, g+12] if g >= 4 else [g]:
            nums = Counter({j+1: 3 for j in pair_slots(kind)})
            move(kind, b, gap, nums)
            cases += 1
    for kind in PREFIXES:
        for b in [int(kind[-1])+6, 38, 49]:
            g = -1 if b % 4 == residue(kind) else 17
            for t in (0, 4):
                nums = Counter({j+1: t for j in pair_slots(kind)})
                move(kind, b, g, nums)
                cases += 1
    print(f"Checked {cases} extensions including combinations.")
    total = 0
    for n in range(1, 8):
        for counts in product((1, 2, 3), repeat=n):
            if possible(counts):
                assign(counts)
                total += 1
    for word in PREFIXES:
        # Put each of the 13 cases in a longer balanced list.
        E = positions(word)
        for j in pair_slots(word):
            E.extend([j+1]*6)
        E.extend([41, 59, 74])
        E[-1] += (reduce(xor, E[:-1])-E[-1]) % 4
        counts = [1]*(max(E)+1)
        for j in E:
            counts[j] += 1
        assign(counts)
        total += 1
    print(f"Checked {total} complete assignments.")


if __name__ == "__main__":
    main()
