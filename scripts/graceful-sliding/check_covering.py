# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Small checks for the shortest interval argument.

Work on the contracted pieces, with X and Y the pieces of the cut.
The input n is the number m-1 of short lengths. No assumption of a bad
component is needed. The existing check_copy_periods.py tests the word
count separately.
"""

import argparse
from itertools import combinations, permutations, product


def parts(edges):
    """Check acyclicity, returning the partition on the named pieces."""
    root = {x: x for x in "XYZAPQTUVM"}
    for x, y in edges:
        a, b = root[x], root[y]
        assert a != b, edges
        root = {k: b if v == a else v for k, v in root.items()}
    return root


def crosses(edges, left, right):
    """The old join XY must be on the new pair's path."""
    r = parts(edges)
    assert r["X"] != r["Y"]
    assert {r[left], r[right]} == {r["X"], r["Y"]}, (edges, left, right)


def choices(n):
    offsets = range(1, n + 1)
    worst = worst_second = 0
    for d, e in combinations(offsets, 2):
        good = [k for k in offsets
                if len({0, d, e, k, abs(d - k), abs(e - k)}) == 6]
        worst = max(worst, n - len(good))
        assert n - len(good) <= 9
        # An exception at d or e can avoid one preliminary link, even
        # after avoiding d,e,k. Exceptions at k have two distinct choices.
        for k in good:
            for i in (d, e):
                allowed = {abs(t - i) for t in good} - {d, e, k}
                assert len(allowed) >= 2
                worst_second = max(worst_second, n - len(allowed))
    # All possible conflicts among the four candidates. A self-index
    # means no conflict within the four.
    for f in product(range(4), repeat=4):
        assert any(f[x] != y and f[y] != x
                   for x, y in combinations(range(4), 2))
    return worst, n - worst_second


def attachment():
    # In a one-candidate tie, the three translated labels meet at
    # most one actual label in S. Q, P and M are other ordinary parts.
    trials = 0
    for x, y, mid in product("XYQPM", repeat=3):
        if x == y:
            links = []
        elif sum(k in "XY" for k in (x, y, mid)) <= 1:
            links = [(k, mid) for k in (x, y) if k != mid]
        else:
            continue
        before = parts(links + [("U", x)])
        after = parts(links + [("U", y)])
        for a, b in combinations(before, 2):
            assert (before[a] == before[b]) == (after[a] == after[b])
        trials += 1

    # Once each exception is joined to X or Y, allow arbitrary sides
    # independently at the three contacts of each candidate.
    for loc in "XYUV":
        for uv in product("XY", repeat=6):
            contacts = {"U": uv[:3], "V": uv[3:]}
            first, second = ("V", "U") if loc == "V" else ("U", "V")
            fixed = (first, contacts[first][2])
            for j, side in enumerate("YX"):
                # j=0 spends d at second, leaving e for AY.
                links = [fixed, (second, contacts[second][j]), ("A", side)]
                root = parts(links)
                if root[loc] != root["A"]:
                    crosses(links, "A", loc)
                    break
            else:
                raise AssertionError((loc, uv))
            trials += 1
    return trials


def different_parts(n):
    # X contains r_u and Y contains r_v. The case in which both
    # positions lie off X and Y uses the auxiliary index j.
    crosses([], "X", "Y")
    crosses(["PX"], "P", "Y")
    crosses(["QA", "AY"], "X", "Q")
    for middle in "XYPQT":
        if middle == "Y":
            links = ["PY", "QA", "AX"]
        elif middle == "Q":
            links = ["PX", "QY"]
        else:
            path = [("P", middle), (middle, "X")]
            links = [(x, y) for x, y in path if x != y] + ["QA", "AY"]
        crosses(links, "P", "Q")
    largest = 0
    offsets = range(1, n + 1)
    for i, u, v in permutations(offsets, 3):
        bad = 0
        for j in offsets:
            if j in (i, u, v):
                continue
            d = abs(i - j)
            if len({i, v, d, abs(j - u)}) != 4 or d == u or (
                abs(j - v) == abs(i - u)
            ):
                bad += 1
        largest = max(largest, bad)
        assert bad <= 13 and bad < n - 3
    return largest


def same_part(n):
    # Detach Z from the part I of r_i, and put length g at Az.
    # In the first slide XY remains in place, and Z was joined to I.
    for i in "XP":
        # Fix the other short edges first. The end z has contracted
        # to one of the two sides of the cut at g.
        for z, other in ((i, "Z"), ("Z", i)):
            r = parts(["XY", ("A", other)])
            assert {r[i], r["Z"]} == {r["A"], r[z]}
        # j is in a different part, assigned to Y. A may now have
        # joined either side, one of the extra parts or another tree.
        for j, z in product("YQ", "XYPQT"):
            links = [("A", z), ("Z", j)]
            if i != "X":
                links.append((i, "X"))
            if j != "Y":
                links.append((j, "Y"))
            crosses(links, i, "Z")

    largest = 0
    offsets = range(1, n + 1)
    for u, v in permutations(offsets, 2):
        for i in offsets:
            if i == v:
                continue
            bad = 0
            for j in offsets:
                if j == u or j == i:
                    continue
                lengths = [abs(i - j)]
                if i != u:
                    lengths.append(abs(i - u))
                if j != v:
                    lengths.append(abs(j - v))
                bad += len(lengths) != len(set(lengths))
            largest = max(largest, bad)
            assert bad <= 5
    return largest


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--short", type=int, default=39)
    n = parser.parse_args().short
    assert n >= 39
    print("Short lengths", n)
    print("Attachment trials", attachment())
    bad, available = choices(n)
    print("Most bad offsets", bad, "fewest remaining lengths", available)
    print("Most exclusions beyond i, u, v", different_parts(n))
    print("Most conflicts per order", same_part(n))
