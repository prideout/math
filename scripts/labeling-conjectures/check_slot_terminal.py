#!/usr/bin/env -S uv run --no-project
"""Check and construct the last level in graceful-slot-terminal.md."""

from collections import Counter
from functools import reduce
from itertools import product
from operator import xor

from check_slot_residues import (
    PREFIXES, append, assign, check, columns, cuts_for_pairs, exception,
    insert_pairs, kept, move, pair_slots, positions, prefix,
)


def parity(counts):
    p, q = sum(counts[::2]), sum(counts[1::2])
    return (sum(((j+1)//2)*c for j, c in enumerate(counts))-p*q) % 2 == 0


def masks(n, k):
    """Allowed exclusive ors of the positions with even child counts."""
    return {reduce(xor, range(n-d, n), 0) % 4
            for d in range(k % 2, min(n, 3)+1, 2)}


def width(counts):
    """Largest prefix whose parity vector agrees up to complementation."""
    n = len(counts)
    selected = [j for j, c in enumerate(counts) if c % 2 == 0]
    s = reduce(xor, selected, 0) % 4
    for d in range(len(selected) % 2, min(n, 3)+1, 2):
        if reduce(xor, range(n-d, n), 0) % 4 == s:
            return n-d
    return None


# When the last proposed move ends in one of the exceptional words,
# take the entire remaining piece at once. Cuts are for added pairs.
FINISH = {
    "014": ([0, 0, 3, 1], [2, 3, -1], [(2, 3, 0), (3, 3, 0)]),
    "025": ([0, 1, 2, 3, 1], [4, 3, -1], [(3, 3, 0), (4, 4, 0)]),
    "033": ([0, 1, 2], [2, 2, -1], [(1, 1, 0), (2, 2, 0)]),
    "066": ([0, 1, -1, 4, 5, 4], [3, 5, 2], [(4, 5, 1), (5, 6, 1)]),
    "077": ([0, 1, 2, -1, 5, 6, 6], [4, 6, 3], [(5, 7, 1), (6, 7, 1)]),
    "02225": ([0, 1, 2, 3, 1, 1], [4, 1, 3, -1],
              [(1, 1, 0), (3, 3, 0), (4, 4, 0)]),
    "06669": ([0, 1, 2, 3, -1, 5, 8, 7, 6, 5], [5, 5, 7, 4],
              [(5, 8, 0), (8, 8, 1), (7, 9, 2)]),
}
ODD = ([0, 1], [2, -1], [(1, 1, 0), (2, 2, 0)])


def with_pairs(data, numbers):
    high, low, cuts = data
    a, b = high[:], low[:]
    insert_pairs(a, b, cuts, numbers)
    return a, b


def finish_case(name):
    word = name[:-2]
    b, c = positions(name[-2:])
    u = c-2
    if int(word[-1]) >= u or (b != c and b >= u):
        return None
    _, t = kept(word, b, c-b)
    assert t in (u-1, u)
    first = 2-(u-t)
    last = 1+(u-t)+(b == c)
    return u, first, last


def test_finishes():
    assert set(FINISH) == {w for w in PREFIXES if finish_case(w)}
    for name in PREFIXES:
        word = name[:-2]
        b, c = positions(name[-2:])
        assert c-kept(word, b, c-b)[1] in (2, 3)
        if name in FINISH:
            u, first, last = finish_case(name)
            extra = positions(word) + ([b] if b < c else [])
            extra += [u]+[u+1]*first+[u+2]*last
            target = Counter(range(u-1))
            target.update(i-1 for i in extra)
            high, low, cuts = FINISH[name]
            check((high, low), u-1, target)
            needed = pair_slots(word) | {u, u+1}
            cuts_for_pairs(high, low, cuts, needed, len(high))
    high, low, cuts = ODD
    check((high, low), 0, Counter([-1, 0, 1, 2]))
    cuts_for_pairs(high, low, cuts, {1, 2}, len(high))


def finish(out, pending, w, tail):
    a, word, numbers, b = pending
    u = w-a
    assert int(word[-1]) < u and (b is None or b < u)
    assert tail[0] == 1
    A, B = tail[1], tail[2] if len(tail) == 3 else 0
    c = u+len(tail)-1
    if b is None:
        b = c if tail[-1] >= 2 else u+1
    assert b < c or tail[-1] >= 2
    name = exception(word, b, c-b)
    if name:
        assert len(tail) == 3
        v, first, last = finish_case(name)
        assert v == u and A >= first and B >= last
        numbers[u+1] = (A-first)//2
        numbers[u+2] = (B-last)//2
        append(out, *with_pairs(FINISH[name], numbers))
        return out

    block, t = move(word, b, c-b, numbers)
    append(out, *block)
    A -= (b == u+1)+(c == u+1)
    B -= (b == u+2)+(c == u+2)
    assert min(A, B) >= 0
    if t == u-1:
        assert A % 2 == B % 2 == 1
        append(out, *with_pairs(ODD, {2: A//2, 3: B//2}))
    else:
        assert t == u and A % 2 == B % 2 == 0
        assert A or not B
        if B:
            append(out, [0], [])
            append(out, [0]*(B//2), [0]*(B//2))
            append(out, [], [-1])
            A -= 2
        append(out, [0]*(A//2), [0]*(A//2))
        append(out, [], [-1])
    return out


def place(counts, w):
    if len(counts) == w:
        return assign(counts)
    if counts[w] >= 2:
        altered = counts[:]
        altered[w] -= 1
        out = place(altered, w+1)
        append(out, [], [-1])
        return out
    if len(counts) == w+1:
        high, low = assign(counts[:-1]+[2])
        assert high.pop() == w
        return high, low
    out, pending = prefix(counts[:w])
    assert pending
    return finish(out, pending, w, counts[w:])


def terminal(counts):
    assert counts and min(counts) >= 1
    w = width(counts)
    assert parity(counts) == (w is not None)
    if w is None:
        return None
    out = place(list(counts), w)
    return check(out, w, Counter(dict(enumerate(counts))))

def verify(counts):
    n = len(counts)
    selected = [j for j, c in enumerate(counts) if c % 2 == 0]
    allowed = masks(n, len(selected))
    assert (reduce(xor, selected, 0) % 4 in allowed) == parity(counts)
    result = terminal(counts)
    if result is None:
        return False
    high, low = result
    N = sum(counts)
    z = columns(high, low)
    l = n//2+1
    h = l+N-1
    parents = [h-j//2 if j % 2 == 0 else -l+(j+1)//2 for j in range(n)]
    labels = [i//2 if i % 2 == 0 else N-1-i//2 for i in z]
    lengths = [abs(parents[j]-x) for j, x in zip(high+low, labels)]
    assert sorted(labels) == list(range(N))
    assert lengths == list(range(h, h-len(high), -1))+list(range(l, l+len(low)))
    return True


def main():
    test_finishes()
    print("Verified the seven endings, the odd case and their pair cuts.")
    total = 0
    for n in range(1, 8):
        for counts in product((1, 2, 3), repeat=n):
            total += verify(counts)
    for name in FINISH:
        u, A, B = finish_case(name)
        word = name[:-2]
        b, c = positions(name[-2:])
        for k in [0, 3]:
            counts = [1]*u+[1, A+2*k, B+2*k]
            for i in positions(word)+([b] if b < c else []):
                counts[i] += 1
            for j in pair_slots(word):
                counts[j+1] += 2*k
            assert verify(counts)
            total += 1
    for name in ("0", *PREFIXES):
        for u in (29, 42):
            base = [1]*u
            for j in positions(name):
                base[j] += 1
            for j in pair_slots(name):
                base[j+1] += 4
            for b in (None, u-4, u-3, u-2, u-1):
                for end in ([1, 6], [1, 5], [1, 7, 1], [1, 1, 4],
                            [1, 2, 5], [1, 4, 2], [1, 5, 7]):
                    counts = base+end
                    if b is not None:
                        counts[b] += 1
                    if width(counts) == u:
                        assert verify(counts)
                        total += 1
    print(f"Checked labels and lengths in {total} terminal assignments.")


if __name__ == "__main__":
    main()
