#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["snappy"]
# ///
"""Test the doubling conjectures in workbook/prime-knot-counts.md on the tabulated diagrams.

usage: check_doubling.py [--others] [--merge] [n ...]
       (default: n = 5 to 11, about 10 seconds; n = 12 takes about 40 seconds more)

Replaces each crossing of the diagram of each prime knot with n crossings by a twist of two crossings
with the same sign, in the one way that gives a knot. SnapPy identifies the results by an isometry
with a manifold in its census. Then we look for a matching that sends every knot to a different prime
knot with n + 1 crossings. Mirror images are not distinguished. It prints:

- the size of the matching, and of one that uses only nonalternating knots on both sides;
- the size of the matching when each knot may only use the doublings that start a new twist, or if
  there are none, those that make the shortest twist; and when it may only make a longest twist longer;
- the number of doublings that do not give a prime knot with n + 1 crossings, which the Strong
  Doubling Conjecture says is zero;
- the average number of different children of a knot, and of parents of a child.

--others  also doubles every crossing of up to 4 other minimal diagrams of each nonalternating knot,
          found by random Reidemeister moves (about two minutes for n = 8 to 12; the number of
          diagrams found varies a little between runs)
--merge   instead merges each bigon of the tabulated diagrams into one crossing, and counts how often
          the crossing number drops by more than one
"""

import random
import re
import sys
from multiprocessing import Pool

import snappy

sys.setrecursionlimit(100000)


def twists(pd, i):
    """The two ways to double crossing i. Its ends are a, b, c, d in cyclic order, a to c is below."""
    a, b, c, d = pd[i]
    x = max(map(max, pd)) + 1
    y = x + 1
    rest = pd[:i] + pd[i + 1 :]
    # The new crossings keep the corner types of crossing i, so the bigon between them alternates.
    return rest + [[a, b, x, y], [y, x, c, d]], rest + [[a, x, y, d], [x, b, c, y]]


def merges(pd):
    """Undo a doubling: each pair of crossings that bound an alternating bigon, merged into one."""
    return list(bigons(pd).values())


def bigons(pd):
    """The pairs of crossings that bound an alternating bigon, with the diagram after merging them."""
    out = {}
    for i, p in enumerate(pd):
        for j, q in enumerate(pd):
            rest = [c for k, c in enumerate(pd) if k not in (i, j)]
            for X in (p, p[2:] + p[:2]):  # rotating by two describes the same crossing
                for Y in (q, q[2:] + q[:2]):
                    if i != j and X[2] == Y[1] and X[3] == Y[0] and X[2] != X[3]:
                        out.setdefault(frozenset((i, j)), rest + [[X[0], X[1], Y[2], Y[3]]])
                    if i != j and X[1] == Y[0] and X[2] == Y[3] and X[1] != X[2]:
                        out.setdefault(frozenset((i, j)), rest + [[X[0], Y[1], Y[2], X[3]]])
    return out


def crossings(name):
    m = re.match(r"K(\d+)[an]\d+$", name) or re.match(r"(\d+)_\d+$", name)
    return int(m.group(1)) if m else None


def identify(link):
    exterior = link.exterior()
    for _ in range(6):
        try:
            names = [str(m).split("(")[0] for m in exterior.identify()]
        except Exception:  # not hyperbolic, or a bad triangulation
            names = []
        names = [s for s in names if crossings(s)]
        if names:
            return max(names, key=lambda s: s.startswith("K"))
        exterior.randomize()
    return None


def twist_length(pd, i):
    """The number of crossings in the twist (a chain of bigons) that contains crossing i."""
    group = {i}
    pairs = list(bigons(pd))
    while True:
        more = {j for pair in pairs if pair & group for j in pair} - group
        if not more:
            return len(group)
        group |= more


def doublings(pd):
    """For each crossing: the knot obtained by doubling it (None where SnapPy finds no prime knot),
    and the length of the twist that contains the two new crossings."""
    out = []
    for i in range(len(pd)):
        double = [t for t in twists(pd, i) if len(snappy.Link(t).link_components) == 1]
        assert len(double) == 1  # Lemma 2
        out.append((identify(snappy.Link(double[0])), twist_length(double[0], len(pd))))
    return out


def children(name):
    """The children of a knot: all of them, and those allowed by two rules for choosing the crossing."""
    pd = [list(c) for c in snappy.Link(name).PD_code()]
    kids = doublings(pd)
    good = [(k, t) for k, t in kids if k and crossings(k) == len(pd) + 1]
    shortest = min(t for _, t in good)  # 2 if some doubling starts a new twist
    longest = max(t for _, t in good)
    rules = [sorted({k for k, t in good if t == x}) for x in (shortest, longest)]
    return name, sorted({k for k, _ in good}), rules, len(kids) - len(good)


def other_diagrams(name, want=4, tries=40):
    """Up to `want` further minimal diagrams, told apart by their writhe and face sizes."""
    random.seed(name)  # SnapPy's random moves use this generator, but its simplification still varies
    link = snappy.Link(name)

    def signature(L):
        return abs(sum(c.sign for c in L.crossings)), sorted(len(f) for f in L.faces())

    seen, out = [signature(link)], []
    for _ in range(tries):
        L = link.copy()
        L.backtrack(steps=random.randint(10, 60))
        L.simplify("global")
        if len(L.crossings) == len(link.crossings) and signature(L) not in seen:
            seen.append(signature(L))
            out.append([list(c) for c in L.PD_code()])
            if len(out) == want:
                break
    return out


def others(name):
    n, total, bad = crossings(name), 0, 0
    diagrams = other_diagrams(name)
    for pd in diagrams:
        kids = doublings(pd)
        total += len(kids)
        bad += sum(1 for k, _ in kids if not k or crossings(k) != n + 1)
    return len(diagrams), total, bad


def merged(name):
    """For each bigon of the diagram: 'link', or how far the crossing number drops (None: not found)."""
    n, out = crossings(name), []
    for pd in merges([list(c) for c in snappy.Link(name).PD_code()]):
        L = snappy.Link(pd)
        if len(L.link_components) > 1:
            out.append("link")
        else:
            k = identify(L)
            out.append(n - crossings(k) if k else None)
    return name, out


def matching(graph):
    partner = {}

    def augment(u, seen):
        for v in graph[u]:
            if v not in seen:
                seen.add(v)
                if v not in partner or augment(partner[v], seen):
                    partner[v] = u
                    return True
        return False

    return sum(augment(u, set()) for u in graph)


def main():
    flags = {a for a in sys.argv[1:] if a.startswith("--")}
    ns = [int(a) for a in sys.argv[1:] if not a.startswith("--")] or range(5, 12)
    with Pool(8) as pool:
        for n in ns:
            names = [m.name() for m in snappy.HTLinkExteriors(cusps=1, crossings=n)]
            if "--merge" in flags:
                result = pool.map(merged, names, chunksize=4)
                drops = [d for _, out in result for d in out if d != "link"]
                worse = [k for k, out in result if any(d not in ("link", 1, None) for d in out)]
                print(
                    f"{n}: {len(drops)} bigons merge into a knot; the crossing number drops by 1 in "
                    f"{drops.count(1)}, by more (at most {max([d for d in drops if d], default=0)}) in "
                    f"{len([d for d in drops if d not in (1, None)])}, and {drops.count(None)} results are "
                    f"not prime or not identified; drops by more than one occur in {len(worse)} knots: "
                    f"{len([k for k in worse if 'n' in k])} of the {len([k for k in names if 'n' in k])} "
                    f"nonalternating ones, e.g. {worse[:2]}",
                    flush=True,
                )
                continue
            result = pool.map(children, names, chunksize=4)
            graph = {k: c for k, c, _, _ in result}
            non = {k: [s for s in c if "n" in s] for k, c in graph.items() if "n" in k}
            fresh = {k: rules[0] for k, _, rules, _ in result}
            longest = {k: rules[1] for k, _, rules, _ in result}
            parents = sum(len(c) for c in graph.values()) / len(set().union(*graph.values()))
            print(
                f"{n} -> {n + 1}: {matching(graph)} of {len(graph)} knots matched; nonalternating only: "
                f"{matching(non)} of {len(non)}; preferring new twists: {matching(fresh)}; "
                f"lengthening a longest twist: {matching(longest)}; doublings without a prime knot of "
                f"{n + 1} crossings: {sum(b for *_, b in result)} of {n * len(names)}; children per knot "
                f"{sum(map(len, graph.values())) / len(graph):.2f}, parents per child {parents:.2f}",
                flush=True,
            )
            if "--others" in flags:
                found = pool.map(others, [k for k in names if "n" in k], chunksize=2)
                print(
                    f"   other minimal diagrams: {sum(d for d, _, _ in found)}, their doublings: "
                    f"{sum(t for _, t, _ in found)}, without a prime knot of {n + 1} crossings: "
                    f"{sum(b for _, _, b in found)}",
                    flush=True,
                )


if __name__ == "__main__":
    main()
