#!/usr/bin/env -S uv run --no-project
"""Check the level construction in graceful-levels.md."""

from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations, product
from operator import xor

from check_slot_residues import assign, columns
from check_slot_terminal import masks, terminal, width


def choices(places, k):
    """One k-subset for each possible exclusive or, in linear time."""
    bins = [[] for _ in range(4)]
    for z in places:
        bins[z % 4].append(z)
    ans = {}
    for parity in product((0, 1), repeat=4):
        if sum(parity) > k or (k-sum(parity)) % 2:
            continue
        if any(len(batch) < u for batch, u in zip(bins, parity)):
            continue
        needed = k-sum(parity)
        selected = []
        for batch, u in zip(bins, parity):
            add = min(needed, 2*((len(batch)-u)//2))
            selected.extend(batch[:u+add])
            needed -= add
        if needed == 0:
            mask = reduce(xor, (i for i in range(4) if parity[i]), 0)
            ans[mask] = selected
    return ans


def order(groups, size, degree, masks=(0,)):
    """Each pair is an unordered sibship and its assigned set of slots."""
    previous = {0}
    history = []
    for children, places in groups:
        assert len(children) == len(places)
        even = [v for v in children if degree[v] % 2 == 0]
        odd = [v for v in children if degree[v] % 2 == 1]
        options = choices(places, len(even))
        back = {a ^ b: (a, chosen)
                for a in previous for b, chosen in options.items()}
        history.append((back, odd, even, places))
        previous = set(back)
    mask = next((a for a in masks if a in previous), None)
    if mask is None:
        return None
    sequence = [None]*size
    for back, odd, even, places in reversed(history):
        mask, chosen = back[mask]
        chosen = set(chosen)
        for z in places:
            sequence[z] = (even if z in chosen else odd).pop()
        assert not even and not odd
    assert mask == 0 and None not in sequence
    return sequence


def arrays(levels):
    """Input is a list of child counts for each nonleaf level, in BFS order."""
    size = 1
    parent = [-1]
    degree = []
    kids = []
    for level in levels:
        assert len(level) == size and min(level) > 0
        for c in level:
            v = len(degree)
            degree.append(c)
            kids.append(list(range(len(parent), len(parent)+c)))
            parent.extend([v]*c)
        size = sum(level)
    degree.extend([0]*size)
    return parent, degree, kids


def transition(counts):
    """Use ordinary slots or exchange the sides at the next level."""
    n, m = len(counts), sum(counts)
    assert n % 2 == m % 2 == 1
    w = width(counts)
    if w is None:
        return None
    switch = w != n
    if not switch:
        high, low = assign(counts)
    else:
        assert w == n-2
        tail = [1+(x % 2 == 0) for x in counts[-2:]]
        high, low = terminal(list(counts[:-2])+tail)
        assert low.pop() == n-2
        # Both tail positions are next to the cursor n-1.
        for j in (n-2, n-1):
            d = (counts[j]-tail[j-w])//2
            high.extend([j]*d)
            low.extend([j]*d)
        high.append(n-2)
    assert Counter(high+low) == Counter(dict(enumerate(counts)))
    assert len(high)-len(low) == n
    z = [x ^ int(switch) for x in columns(high, low)]
    assert sorted(z) == list(range(m))
    return high, low, z, switch


def label(levels):
    parent, degree, kids = arrays(levels)
    M = len(parent)-1
    value = [0]*(M+1)
    lo, hi, high_first = 1, M, True
    groups = [(kids[0], list(range(degree[0])))]
    for depth in range(1, len(levels)+1):
        n = sum(levels[depth-1])
        if depth < len(levels) and n % 2 == 0:
            return None
        if depth == len(levels):
            sequence = [None]*n
            for children, places in groups:
                for v, z in zip(children, places, strict=True):
                    sequence[z] = v
        else:
            k = sum(c % 2 == 0 for c in levels[depth])
            sequence = order(groups, n, degree, sorted(masks(n, k)))
            if sequence is None:
                return None
        for j, v in enumerate(sequence):
            if (j % 2 == 0) == high_first:
                value[v] = hi
                hi -= 1
            else:
                value[v] = lo
                lo += 1
        if depth == len(levels):
            break
        counts = [degree[v] for v in sequence]
        final = depth+1 == len(levels)
        if final:
            h, l = terminal(counts)
            slots, switch = columns(h, l), False
        else:
            if sum(counts) % 2 == 0:
                return None
            h, l, slots, switch = transition(counts)
        sets = defaultdict(list)
        for j, z in zip(h+l, slots, strict=True):
            sets[j].append(z)
        if not final:
            for j, c in enumerate(counts):
                need = 1 + (c >= 5) + (c >= 7) + (c >= 9)
                assert len({z % 4 for z in sets[j]}) >= need
        groups = [(kids[v], sets[j]) for j, v in enumerate(sequence)]
        if not switch:
            high_first = not high_first
    assert lo == hi+1
    assert sorted(value) == list(range(M+1))
    assert sorted(abs(value[v]-value[parent[v]]) for v in range(1, M+1)
                  ) == list(range(1, M+1))
    return value


def main():
    # Check the four-bin test against direct choice on short sibships.
    for counts in product((0, 1, 2), repeat=4):
        places = [j+4*t for j, n in enumerate(counts) for t in range(n)]
        for k in range(len(places)+1):
            masks = {reduce(xor, p, 0) % 4 for p in combinations(places, k)}
            assert set(choices(places, k)) == masks
    for n in range(1, 24, 2):
        for k in range(0, n+1, 2):
            assert (0 in choices(range(n), k)) == ((n, k) != (3, 2))

    examples = [
        [[5], [2, 1, 3, 1, 2]],
        [[5], [9, 1, 2, 2, 1], [2, 2]+[1]*13],
        [[7], [2, 2, 2, 1, 2, 2, 2], [1]*13],
    ]
    for n in [1, 3, 5, 7, 15, 33]:
        for height in range(2, 8):
            levels = [[n]]
            for i in range(1, height):
                size = sum(levels[-1])
                next_row = [1]*size
                next_row[0] = 9 + 2*(i % 2)
                if size >= 5:
                    next_row[1] += 1
                    next_row[2+i % 3] += 1
                levels.append(next_row)
            examples.append(levels)
    examples.append([[3], [1, 2, 2], [1]*5])
    for n in (3, 5, 7):
        for counts in product((1, 2, 3), repeat=n):
            if n % 2 == sum(counts) % 2:
                transition(counts)
    for n in (3, 5, 7):
        for p in range(n):
            first = [1]*n
            first[p] = 7
            if n == 3:
                first = [2, 2, 2]
                first[p] = 7
            size = sum(first)
            k = sum(first[:p])
            second = [1]*size
            second[k:k+2] = [2, 8]
            third = [1]*sum(second)
            third[k:k+3] = [3, 2, 2]
            examples.append([[n], first, second, third])
    for n in range(1, 14, 2):
        for k in range(n+1):
            examples.append([[n], [2]*k+[1]*(n-k)])
    for t in range(1, 7):
        for rest in (1, 2):
            last = [2]*t+[3]*(7-t)+[rest, 1, 1, 1]
            examples.append([[5], [7, 1, 1, 1, 1], last])
    examples += [[[4]], [[3], [1, 1, 1], [2, 2, 2]]]
    for m in (5, 7, 9, 11):
        for t in range(1, m):
            first = [m, 5, 1, 2, 2, 1, 1]
            if not (m >= 9 or (m >= 7 and 2 <= t <= m-2)
                    or (m >= 7 and t % 2)):
                continue
            second = [2]*t + [1]*(m-t)
            second.extend([1+(t % 2)]+[1]*(sum(first)-1-m))
            examples.append([[7], first, second])
    for tree in examples:
        assert label(tree) is not None
    print("Verified sibling choices and", len(examples), "tree labelings.")


if __name__ == "__main__":
    main()
