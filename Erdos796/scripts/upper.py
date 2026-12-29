#!/usr/bin/env python3
"""Reproduce the upper certificate for Gamma796.NumericUpper.

Python is optional. The Lean kernel checks all four bit sets and the
rational comparison independently of this generator.
"""

from fractions import Fraction
from math import comb, isqrt


N = 729
WIDTHS = (2, 4, 6)


def greedy_right(width, limit):
    right = set()
    for a in range(1, limit + 1):
        # A new right factor is necessary unless an earlier factor works.
        if not any(a % d == 0 and a // d in right for d in range(2, width + 1)):
            right.add(a)
    return right


def bits(values):
    return hex(sum(1 << v for v in values))


def main():
    right = {d: greedy_right(d, N) for d in WIDTHS}
    primes = {p for p in range(2, N + 1) if all(p % d for d in range(2, isqrt(p) + 1))}
    for d in WIDTHS:
        print(f"D={d}, |R|={len(right[d])}", bits(right[d]))
        if not all(any(a % t == 0 and a // t in right[d] for t in range(1, d + 1))
                   for a in range(1, N + 1)):
            raise ValueError("Incomplete grid")
    print("primeBits", bits(primes))
    head = Fraction()
    for j in range(1, N + 1):
        cap = min([j] + [sum(r <= j for r in right[d]) + comb(d, 2) for d in WIDTHS])
        head += Fraction(cap - 1 - sum(p <= j for p in primes), j * (j + 1))
    if not head < Fraction(11, 8):
        raise ValueError("Prefix upper bound failed")
    # N = 3^6, so the two integrals have sum 6/3 + 9/(2*3^2).
    tail = Fraction(6, 3) + Fraction(9, 2 * 3**2)
    print(f"head = {head} < 11/8")
    print(f"Gamma <= head + {tail} < {Fraction(11, 8) + tail}")


if __name__ == "__main__":
    main()
