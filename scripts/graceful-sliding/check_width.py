# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check the sharp rank bounds for intervals of lower endpoints.

Enumerate possible component words after contracting 0 and N. A length
can preserve a word precisely when a whole allowed interval consists
of pairs with equal symbols. Test all interval widths simultaneously.
"""

import argparse


def words(n):
    def visit(prefix, q):
        if len(prefix) == n:
            if 1 < q < n:
                yield prefix + (0,), q
            return
        for c in range(q + 1):
            yield from visit(prefix + (c,), max(q, c + 1))

    yield from visit((0,), 1)


def capacities(word):
    """Maximal width of a window that respects this partition."""
    n = len(word) - 1
    for d in range(1, n):
        best = run = 0
        for a, b in zip(word, word[d:]):
            run = run + 1 if a == b else 0
            best = max(best, run)
        yield n if best == n + 1 - d else best


def check(n):
    a = b = c = 0
    count = 0
    for word, q in words(n):
        count += 1
        runs = list(capacities(word))
        rank = n - q
        all_lengths = sorted(runs, reverse=True)
        # Largest widths for which rank or rank + 1 lengths can be kept.
        a = max(a, all_lengths[rank])
        b = max(b, sorted(runs[1:], reverse=True)[rank - 1])
        c = max(c, all_lengths[rank - 1])
    # Singletons after contraction cannot contain any of these edges.
    bounds = (a + 1, b + 1, c + 1)
    expected = (n // 3 + 1, n // 3 + 1, (n + 1) // 3 + 1)
    assert bounds == expected, (n, bounds, expected)
    print(n, count, *bounds, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-length", default=10, type=int)
    args = parser.parse_args()
    print("N partitions existence slack_without_unit slack_proper")
    for n in range(3, args.max_length + 1):
        check(n)


if __name__ == "__main__":
    main()
