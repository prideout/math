#!/usr/bin/env -S uv run --no-project
"""Check and construct branch transfers in graceful-branch-transfer.md."""

from collections import Counter
from itertools import combinations, product

from check_odd_levels import arrays, choose, columns, rows, terminal


def reflect(S, total):
    return {total-x for x in S}


def options(M, Q, t):
    """Minimum transferred set, optional orbits. Q is the non-neighbor set."""
    assert M >= 1 and t > 0 and Q <= set(range(1, M))
    if Q != reflect(Q, M) or any(v <= t for v in Q):
        return None
    forced = {v-t for v in Q}-Q
    left = set(range(1, M-t))-Q-forced
    extra = [{v, M-t-v} for v in sorted(left) if 2*v <= M-t]
    return forced, extra


def masks(t, a, b, all_choices=False):
    """Slots at the root in the source. Slot 0 is always the new parent."""
    u, v = (a-t)//2, (b-t)//2
    assert min(u, v) >= 0 and (a-t) % 2 == (b-t) % 2 == 0
    keep = list(range(1, u+1))
    choices = [keep]
    if u and v:
        choices.append(keep[:-1]+[u+1])
    if all_choices:
        choices = combinations(range(1, u+v+1), u)
    for I in choices:
        A = set(range(2, 2*t+1, 2))
        for i in I:
            A.update((2*i-1, 2*(i+t)))
        B = set(range(1, a+b+1))-A
        yield sorted(A), sorted(B)


def families(a, b, keep, move):
    return [([1], [0]), (list(range(2, a+2)), keep),
            (list(range(a+2, a+b+2)), move)]


def construct(levels, t, a):
    """Source tree in level order. Children 2 through a+1 stay at the root.

    Return the new parents and labels, or None on failure of the construction.
    """
    parent, degree, kids = arrays(levels)
    M = len(parent)-1
    b = degree[0]-a-1
    assert len(levels) >= 2 and all(x % 2 for L in levels[:-1] for x in L)
    for keep, move in masks(t, a, b):
        plan = rows(families(a, b, keep, move), len(levels)-2, kids, degree)
        if plan is not None:
            break
    else:
        return None
    h, l = terminal([degree[z] for z in plan[-1]])
    last = [None]*(len(h)+len(l))
    remaining = [kids[v][:] for v in plan[-1]]
    for j, z in zip(h+l, columns(h, l)):
        last[z] = remaining[j].pop()
    order = [i for layer in plan+[last] for i in layer]
    assert sorted(order) == list(range(1, M+1))
    vals = [0]*(M+1)
    for j, z in enumerate(order):
        vals[z] = M-j//2 if j % 2 == 0 else 1+j//2
    assert vals[1] == M
    assert sorted(abs(vals[i]-vals[parent[i]]) for i in order
                  ) == list(range(1, M+1))
    Q = set(vals[degree[0]+1:])
    B = set(vals[a+2:a+b+2])
    forced, extra = options(M, Q, t)
    assert forced <= B
    assert all(not (pair & B) or pair <= B for pair in extra)
    for i in range(a+2, a+b+2):
        parent[i] = 1
    new = [0]+[x+t for x in vals[1:]]
    assert sorted(new[1:]) == list(range(t+1, M+t+1))
    assert sorted(abs(new[i]-new[parent[i]]) for i in order
                  ) == list(range(t+1, M+t+1))
    return parent, new


def audit_sets():
    checked = 0
    for m in range(1, 8):
        for parts in product(range(3), repeat=m-1):
            Q = {i for i, v in enumerate(parts, 1) if v == 1}
            B = {i for i, v in enumerate(parts, 1) if v == 2}
            for t in range(1, m+2):
                rule = options(m, Q, t)
                predicted = False
                if rule is not None:
                    forced, extra = rule
                    selected = [E for E in extra if E & B]
                    predicted = forced.union(*selected) == B
                target = Counter(x+t for x in Q | B)
                actual = Counter(Q)+Counter(m-x for x in B)
                assert predicted == (target == actual)
                checked += 1
    print(f"Checked {checked} instances of the set identity.")


def audit_types():
    """Compare the two prescribed choices with all allocations on short lists."""
    total = 0
    for t, u, v in ((1, 1, 1), (2, 1, 2), (2, 2, 1), (1, 2, 2), (3, 2, 2)):
        a, b = t+2*u, t+2*v
        for A, B in product(range(4), repeat=2):
            for i, j in product((0, 1, 2, 3), repeat=2):
                types = [0, 2]+[A]*(a-1)+[i]+[B]*(b-1)+[j]
                kind = {q: divmod(k, 2) for q, k in enumerate(types) if q}
                p = sum(x for x, _ in kind.values()) % 2

                def possible(all_choices):
                    return any(choose(families(a, b, X, Y), kind, p) is not None
                               for X, Y in masks(t, a, b, all_choices))

                assert possible(False) == possible(True)
                total += 1
    print(f"Compared the two allocations with all choices in {total} cases.")


def main():
    audit_sets()
    audit_types()
    tested = 0
    for t, u, v in product(range(1, 6), range(4), range(4)):
        a, b = t+2*u, t+2*v
        n = 1+a+b
        for d in (1, 2):
            assert construct([[n], [d]*n], t, a)
            tested += 1
        assert construct([[n], [3]+[1]*(n-1), [1, 2]+[1]*n], t, a)
        tested += 1
        if u and v:
            for j in (1, n-1):
                counts = [2]*n
                counts[j] = 1
                assert construct([[n], counts], t, a)
                tested += 1
    # Here exactly the second allocation works.
    levels = [[7], [1, 1, 1, 1, 3, 3, 1], [1]+[2]*9+[1]]
    p, degree, kids = arrays(levels)
    succeeds = [rows(families(3, 3, X, Y), 1, kids, degree) is not None
                for X, Y in masks(1, 3, 3)]
    assert succeeds == [False, True]
    assert construct(levels, 1, 3)
    print(f"Checked all labels and lengths on {tested+1} trees.")


if __name__ == "__main__":
    main()
