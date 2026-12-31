# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check the joins in the branch test, after contracting unchanged edges.

Each operation specifies a single length. A temporary short contact
is present at most once. The check is of coverage and acyclicity.
Lifting these steps to slides uses the theorems in the workbook.
"""

from itertools import product


def check(state):
    # A, D, I have roots. B, C, E do not. X is a possible further root.
    roots = "ADIX"
    part = {v: v for v in "ABCDEIX"}
    for u, v in state.values():
        a, b = part[u], part[v]
        assert a != b, state
        part = {x: a if y == b else y for x, y in part.items()}
    assert set(part.values()) == {part[v] for v in roots}, state
    return part


def other(piece):
    return "E" if piece == "D" else "D"


def sequence(old, outside, steps):
    state = dict(d="IE", g="DE", h="A" + old, k="BC")
    check(state)
    for length, edge in steps:
        assert length in state or length in "ks"
        if edge:
            assert state.get(length) != edge
            state[length] = edge
        else:
            assert length in "ks"
            del state[length]
        part = check(state)
    assert set(state) == set("dghk")
    assert part["A"] == part[outside], (state, outside, steps)


def branch(old, target, x):
    h = "h", "A" + target
    k = "k", "C" + x
    g = "g", "BC"
    drop = "s", ""
    if x == "A":
        add = "s", "B" + other(target)
        steps = [k, add, h] if old == "B" else [add, h, k]
        sequence(old, target, [*steps, g, drop])
    elif old == "B":
        sequence(old, x, [k, g])
    elif x in "DE":
        add = "s", "B" + other(x)
        sequence(old, x, [add, k, g, drop])
    else:
        sequence(old, x, [("s", "BE"), k, ("d", "AB"), drop])


def eligible(old, target, contact, endpoint, x):
    away = "C" if old == "B" else "B"
    steps = [("s", away + contact), ("k", ""), ("g", "BC"), ("s", "")]
    if x == "A":
        steps += [("s", "B" + other(target)), ("h", "A" + target),
                  ("k", endpoint + x), ("s", "")]
        sequence(old, target, steps)
    else:
        sequence(old, x, [*steps, ("k", endpoint + x)])


if __name__ == "__main__":
    for args in product("BC", "DE", "ADEIX"):
        branch(*args)
    for args in product("BC", "DE", "DE", "BC", "ADEIX"):
        eligible(*args)
    print("20 branch exchanges and 80 omissions checked")
