# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Test the period count on all binary words, without any tree hypotheses."""

import argparse


def check(n):
    tests = tight = 0
    for word in range(1, 1 << n):
        mask = (1 << n) - 1
        periods = [h for h in range(1, n)
                   if not ((word ^ (word >> h)) & (mask >> h))]
        starts = word
        for length in range(1, n):
            # Bit i survives if a 1 there is followed by 'length' zeros.
            starts &= ~(word >> length)
            # Keep just starts with some later 1.
            counted = starts & ((1 << (word.bit_length() - 1)) - 1)
            if not counted:
                break
            first = (counted & -counted).bit_length() - 1
            last = counted.bit_length() - 1 + length
            limit = max(n - 1 - first, last)
            hits = sum(h <= limit for h in periods)
            assert hits <= counted.bit_count(), (word, length, periods)
            tests += 1
            tight += hits == counted.bit_count()
    return tests, tight


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-labels", type=int, default=17)
    total = equality = 0
    for size in range(3, parser.parse_args().max_labels + 1):
        a, b = check(size)
        total += a
        equality += b
        print(f"{size} labels, {a} tests, {b} tight", flush=True)
    print(f"Total {total}, tight {equality}")
