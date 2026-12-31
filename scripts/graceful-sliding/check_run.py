# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check the four-vertex calculation in the shortest separating run test.

A component of the local two-length problem may have its own value. Check
each component as a separate indicator function, before adding the two
identities or using any global information on the run.
"""

from itertools import combinations

from check_transfers import slide_components, tree


VERTICES = range(4)
EDGES = tuple(combinations(VERTICES, 2))
CUTS = [
    {e for e in EDGES if (mask >> e[0] ^ mask >> e[1]) & 1}
    for mask in range(8)
]


def subsets():
    for n in range(1, len(EDGES) + 1):
        yield from combinations(EDGES, n)


def check():
    fixed = (0, 2)
    # Up to relabeling there are two cases for an ordered pair.
    count = classes = 0
    for other in ((0, 3), (1, 3)):
        for long in subsets():
            eligible = set(long) - {fixed}
            support = {g for g in long if tree((g, fixed, other))}
            if not support:
                continue
            cuts = [cut.intersection(long) for cut in CUTS]
            for short in subsets():
                trees = [
                    (g, fixed, s)
                    for g in long
                    for s in short
                    if tree((g, fixed, s))
                ]
                if {t[0] for t in trees} != eligible:
                    continue
                graph = slide_components(trees)
                parts = {}
                for t in trees:
                    parts.setdefault(graph.find(t), set()).add(t[0])
                for part in parts.values():
                    # F2 sums vanish on all cycles iff this is a cut.
                    if support.intersection(part) not in cuts:
                        raise ValueError((other, long, short, part))
                    classes += 1
                count += 1
    print(f"{count} pairs of sets of joins, {classes} components")


if __name__ == "__main__":
    check()
