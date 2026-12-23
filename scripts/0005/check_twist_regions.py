#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Check Jones unknot detection for bounded twist number.

See workbook/jones-planar-templates.md. Run with uv. Use --size to check
one size, --start and --stop to restrict the sorted template indices,
or --python to skip the optional C++ residue filter.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from contextlib import contextmanager
from itertools import combinations, product
from pathlib import Path
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

from twist_groups import Wirtinger, certify
from twist_lattices import (capping_test, equation, hard_residues,
                            loop_polynomials, maximal, parametrize, solve,
                            value, verify)


# Ports 4i through 4i+3 run clockwise from top left at site i. A diagram
# is an involution giving the partner of each port outside the sites.
def faces(diagram):
    unseen = set(range(len(diagram)))
    while unseen:
        i = min(unseen)
        face = []
        while i in unseen:
            unseen.remove(i)
            face.append(i)
            j = diagram[i]
            i = 4*(j//4) + (j+1) % 4
        yield face


def insert(diagram, i, j):
    """Pinch together two edges as approached along a common face."""
    n = len(diagram)
    result = list(diagram) + [i, diagram[j], j, diagram[i]]
    for k in range(n, n+4):
        result[result[k]] = k
    return tuple(result)


def canonical(diagram, marked):
    """Number sites in order of discovery from each root and direction."""
    def labels(root, step):
        queue = [root]
        order, label = [], {}
        for k in queue:
            if k in label:
                continue
            # In the marked case preserve the pairing (0,1), (2,3).
            if marked and ((k % 2 == 0) != (step == 1)):
                k ^= 1
            for i in range(4):
                port = 4*(k//4) + (k+step*i) % 4
                label[port] = len(order)
                order.append(port)
                queue.append(diagram[port])
        assert len(order) == len(diagram)
        return tuple(label[diagram[i]] for i in order)

    return min(labels(i, step) for i in range(len(diagram)) for step in (1, -1))


def mark(diagram, mask):
    """Rotate the chosen boxes by a quarter turn."""
    def port(i):
        return 4*(i//4) + (i+1) % 4 if mask >> (i//4) & 1 else i

    result = [0] * len(diagram)
    for i, j in enumerate(diagram):
        result[port(i)] = port(j)
    return tuple(result)


def lengths(diagram, mask):
    """Lengths of the circles after joining ends at sites in mask."""
    unseen = set(range(len(diagram)))
    while unseen:
        i = min(unseen)
        size = 0
        while i in unseen:
            unseen.remove(i)
            j = i ^ (1 if mask >> (i//4) & 1 else 3)
            unseen.remove(j)
            size += 1
            i = diagram[j]
        yield size


def templates(limit):
    graphs = {(4, 7, 6, 5, 0, 3, 2, 1)}
    for s in range(2, limit+1):
        if s > 2:
            graphs = {canonical(insert(g, i, j), False) for g in graphs
                      for face in faces(g) for i, j in combinations(face, 2)}
        full = (1 << s) - 1
        diagrams = set()
        for g in graphs:
            assert len(list(faces(g))) == s+2
            for mask in range(1 << s):
                f = mark(g, mask)
                if min(lengths(f, full)) >= 3:
                    diagrams.add(canonical(f, True))
        yield s, len(graphs), sorted(diagrams)


def orientation(f, parity):
    """Return the coefficients of H, or None for a disconnected link."""
    incoming = set()
    i = 0
    while i not in incoming:
        incoming.add(i)
        i = f[i ^ (3 - parity[i//4])]
    if 2*len(incoming) != len(f):
        return None
    return tuple(1 if (p in incoming) == (p+1 in incoming) else -2
                 for p in range(0, len(f), 4))


def large_span(f):
    """Certify span T > h when all powers have magnitude at least two.

    See the degree argument in workbook/jones-planar-templates.md. Return
    False if inconclusive, so the full equation solver gets the diagram.
    """
    s = len(f)//4
    masks = range(1 << s)
    counts = [len(list(lengths(f, m))) for m in masks]
    polynomials, h = loop_polynomials(s, counts)
    # Store Laurent polynomials as signed integers at B = 2^bits.
    # All subsequent combinations use each original coefficient at most
    # once, so the leading term determines the bit length to within a digit.
    bound = sum(abs(c) for p in polynomials for c in p.values())
    bits = (2*bound).bit_length()
    cap = 8*s
    offset = cap + max(abs(i) for p in polynomials for i in p)
    packed = [sum(c << (bits*(i+offset)) for i, c in p.items())
              for p in polynomials]

    def degree(value):
        return abs(value).bit_length()//bits - offset if value else -offset-1

    def visit(upper, lower, total):
        if not upper[0] or not lower[0]:
            return False
        hi, lo = degree(upper[0]), degree(lower[0])
        if hi + lo + total <= h:
            return False
        x = max(upper[1:], key=abs, default=0)
        y = max(lower[1:], key=abs, default=0)
        dx, dy = degree(x)-hi, degree(y)-lo
        if max(dx, dy) < 0:
            return True
        if total == cap:
            return False

        # Select a variable in a competing term. Either the magnitude
        # equals its current lower bound, or raise that bound by one.
        mask = upper.index(x, 1) if dx >= dy else lower.index(y, 1)
        bit = mask & -mask
        keep = [j for j in range(len(upper)) if not j & bit]
        if not visit([upper[j]+upper[j+bit] for j in keep],
                     [lower[j]+lower[j+bit] for j in keep], total):
            return False
        for j in keep:
            upper[j+bit] >>= bits
            lower[j+bit] >>= bits
        return visit(upper, lower, total+1)

    # Simultaneous sign reversal exchanges the two ends.
    full = len(masks)-1
    shifts = [2*bits*m.bit_count() for m in masks]
    for positive in range(1 << (s-1)):
        upper = [packed[positive ^ i] >> k for i, k in enumerate(shifts)]
        lower = [packed[full ^ positive ^ i] >> k for i, k in enumerate(shifts)]
        if not visit(upper, lower, 2*s):
            return False
    return True


def systems(f):
    s = len(f)//4
    full = (1 << s) - 1
    states = [list(lengths(f, m)) for m in range(full+1)]
    counts = list(map(len, states))
    loops = loop_polynomials(s, counts)
    _, h = loops
    # A single crossing admits either marking. Maximize the number of
    # end circles. No marking can admit concatenation to fewer sites.
    large = [i for i in range(s) if counts[full ^ (1 << i)] > counts[full]
             or min(states[full ^ (1 << i)]) < 3]

    parities = defaultdict(list)
    for p in product((0, 1), repeat=s):
        o = orientation(f, p)
        if o:
            parities[o].append(p)
    units = [tuple(int(i == j) for j in range(s)) + (0,) for i in range(s)]
    for o, patterns in parities.items():
        powers = units.copy()
        # b = (H+h)/2. Use b in place of the first parallel power.
        if 1 in o:
            k = o.index(1)
            powers[k] = tuple(2 if j == k else -x for j, x in enumerate(o))
            powers[k] += (-h,)
            b = units[k]
        else:
            assert h % 2 == 0
            b = (-1,)*s + (h//2,)
        excluded = powers + [powers[i][:-1] + (powers[i][-1] - sign,)
                             for i in large for sign in (1, -1)]
        signs = defaultdict(set)
        for p in patterns:
            classes = [p] if 1 not in o else [p[:k]+(j,)+p[k+1:] for j in (0, 1)]
            for v in classes:
                assert tuple(value(a, v) % 2 for a in powers) == p
                signs[(sum(p)+counts[0]-1-value(b, v)) % 2].add(v)
        for sign, allowed in signs.items():
            terms = equation(loops, powers, b, sign)
            yield terms, powers, excluded, allowed


@contextmanager
def residue_filter(python):
    if python:
        yield None
        return
    with TemporaryDirectory() as tmp:
        binary = Path(tmp) / "residues"
        source = Path(__file__).with_name("twist_residues.cpp")
        run(["clang++", "-std=c++17", "-O3", source, "-o", binary],
            check=True)
        yield binary


def sift(binary, problems, modulus, branch=False):
    """Optionally compute a shorter list of candidate residues."""
    if binary is None:
        return [None] * len(problems)

    lines = [str(len(problems))]
    for terms, powers, excluded, allowed in problems:
        lines.append(f"{len(powers)} {modulus} {len(terms)} "
                     f"{len(excluded)} {len(allowed)}")
        for a, c in terms:
            lines.append(" ".join(map(str, a + (c,))))
        for row in [*excluded, *sorted(allowed)]:
            lines.append(" ".join(map(str, row)))
    command = [binary, "--branch"] if branch else [binary]
    result = run(command, input="\n".join(lines) + "\n", stdout=PIPE,
                 text=True, check=True)
    groups = result.stdout.split("!\n")
    assert len(groups) == len(problems)+1 and not groups[-1]
    if branch:
        return [g.splitlines() for g in groups[:-1]]
    return [(tuple(map(int, line.split())) for line in g.splitlines())
            for g in groups[:-1]]


def solution_spaces(problem, output, modulus, cap=None):
    terms, powers, excluded, allowed = problem
    if output is None:
        _, spaces = solve(terms, modulus, allowed.__contains__, excluded)
        return maximal(spaces)
    # Each line is either a complete affine system (leading '=') or a
    # residue for which the accelerator deferred branching to Python.
    width = len(powers) + 1
    spaces, pending = set(), []
    for line in output:
        if line.startswith("="):
            rank, *entries = map(int, line[1:].split())
            assert len(entries) == rank*width
            spaces.add(tuple(tuple(entries[i:i+width])
                             for i in range(0, len(entries), width)))
        else:
            point = tuple(map(int, line.split()))
            assert len(point) == width-1
            if cap is not None:
                choices = cap(terms, excluded, point, modulus)
                if choices is not None:
                    for fixed in choices:
                        _, extra = solve(terms, modulus, None, excluded,
                                         [point], fixed)
                        spaces.update(extra)
                    continue
            pending.append(point)
    if pending:
        points = hard_residues(terms, excluded, pending, modulus)
        _, extra = solve(terms, modulus, None, excluded, points)
        spaces.update(extra)
    return maximal(spaces)


def presentation(f, rows):
    # Orient the port meridians into the boxes. Along an external edge
    # the two meridians are inverses.
    ports = [0] * len(f)
    group = Wirtinger(0)
    for i, j in enumerate(f):
        if i < j:
            group.n += 1
            ports[i], ports[j] = group.n, -group.n
    for i, row in enumerate(rows):
        x, y, z, w = ports[4*i:4*i+4]
        u, v = group.through(i, row, x, y)
        group.relations.extend([(u, w), (v, z)])
    return group


def trivial(f, rows):
    # Renumbering can change the order of the group simplifications.
    for k in range(len(rows)):
        g = tuple((i-4*k) % len(f) for i in f[4*k:]+f[:4*k])
        if certify(lambda r: presentation(g, r), rows[k:]+rows[:k]):
            return True
    return False


def certify_class(f, forms, parity):
    # Changing a representative by two amounts to translating the free
    # variables. It does not change the family. Shorter fixed tangles
    # sometimes give simpler group presentations.
    choices = [(p, p-2, p+2) for p in parity]
    for v in product(*choices):
        rows = tuple(a[:-1] + (value(a, v),) for a in forms)
        assert orientation(f, tuple(a[-1] % 2 for a in rows))
        if trivial(f, rows):
            return True
    # Reversing the two ends of a box by a half turn is also harmless.
    rows = tuple(a[:-1] + (value(a, parity),) for a in forms)
    for mask in range(1, 1 << len(forms)):
        g = mark(mark(f, mask), mask)
        if certify(lambda r: presentation(g, r), rows):
            return True
    return False


def check(f, binary):
    modulus = 16
    full = (1 << (len(f)//4))-1
    if len(list(lengths(f, full))) == 1 and large_span(f):
        return Counter()
    problems = list(systems(f))
    candidates = sift(binary, problems, modulus, branch=True)
    cap = None
    if any(lines and any(not line.startswith("=") for line in lines)
           for lines in candidates):
        counts = [len(list(lengths(f, m))) for m in range(full+1)]
        cap = capping_test(len(f)//4, counts)
    dims = Counter()
    for problem, output in zip(problems, candidates, strict=True):
        terms, powers, _, allowed = problem
        s = len(powers)
        units = [tuple(int(i == j) for j in range(s)) + (0,) for i in range(s)]
        for matrix in solution_spaces(problem, output, modulus, cap):
            verify(matrix, terms)
            coordinates = parametrize(matrix, units)
            forms = parametrize(matrix, powers)
            d = s-len(matrix)
            for p in product((0, 1), repeat=d):
                if tuple(value(a, p) % 2 for a in coordinates) not in allowed:
                    continue
                if not certify_class(f, forms, p):
                    raise AssertionError((f, forms, p))
                dims[d] += 1
    return dims


def run_checks(args, binary):
    for s, graphs, diagrams in templates(args.size or 7):
        if args.size and args.size != s:
            continue
        total = Counter()
        stop = len(diagrams) if args.stop is None else args.stop
        assert 0 <= args.start < stop <= len(diagrams)
        for i in range(args.start, stop):
            dims = check(diagrams[i], binary)
            total.update(dims)
            print(s, i, dict(sorted(dims.items())), flush=True)
        print("total", s, graphs, len(diagrams), args.start, stop,
              dict(sorted(total.items())), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, choices=range(2, 9))
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int)
    parser.add_argument("--python", action="store_true")
    args = parser.parse_args()
    with residue_filter(args.python) as binary:
        run_checks(args, binary)
