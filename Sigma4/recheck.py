"""Independent exact replay of both packed witnesses using Python integers.

Usage: python3 recheck.py matrix.bin primes.bin
No Lean modules, encoder, floating point, or external prime tables are used.
"""
from collections import Counter
from math import comb, prod
from pathlib import Path
import sys


def words(path):
    if sys.byteorder != "little" or not __debug__:
        raise RuntimeError("use little-endian Python with assertions enabled")
    v = memoryview(Path(path).read_bytes()).cast("I")
    assert v.itemsize == 4
    return v


def primes(p, n):
    """Lucas criterion by induction in record order, with exact multiplicities."""
    count = p[0]
    pos = 1 + n + 5 * count
    assert pos <= len(p)
    known = []
    for i in range(count):
        off = 1 + n + 5 * i
        lo, hi, a, start, size = p[off:off+5]
        q = lo + (hi << 32)
        assert q > 1 and start == pos and pos + size <= len(p)
        factors = [known[k] for k in p[pos:pos+size]]  # only earlier records exist
        assert prod(factors) == q - 1 and pow(a, q - 1, q) == 1
        assert all(pow(a, (q - 1) // f, q) != 1 for f in set(factors))
        known.append(q)
        pos += size
    assert pos == len(p)
    bases = [known[k] for k in p[1:n+1]]
    assert 2 < bases[0] and all(x < y for x, y in zip(bases, bases[1:]))
    print(f"Pratt rows={count}, distinct input primes={n}, largest={bases[-1]}", flush=True)
    return bases


def log_interval(a, b):
    """Compare a/b with adjacent powers of two, including negative exponents."""
    assert a > 0 and b > 0
    k = a.bit_length() - b.bit_length()
    a <<= max(0, -k)
    b <<= max(0, k)
    if a < b:
        a <<= 1
        k -= 1
    assert b < a < 2*b
    return k


def product(counts):
    return prod(value**copies for value, copies in counts.items())


def check(matrix_path, primes_path):
    a = words(matrix_path)
    n, r, g, u = a[:4]
    assert (n, r, g, u) == (551500, 170483, 211070, 101062)
    first = 4 + 6*n
    columns = first + r
    forward = columns + 4*(g+u)
    rank, color, source, place, width, start = (a[i:first:6] for i in range(4, 10))
    degree = a[columns+1:forward:4]
    reverse = a[columns+3:forward:4]
    labels = [a[c] + (a[c+2] << 32) for c in range(columns, forward, 4)]
    assert min(labels) > 1 and 2 <= min(degree[:g]) <= max(degree[:g]) <= 12
    assert min(degree[g:]) >= 1
    edges = sum(width)
    assert edges == sum(degree) == 5772239
    assert len(a) == forward + 6*edges and n == r + sum(degree[:g]) - g
    print(f"Forest roots={r}, selected={g}, residual={u}, factor occurrences={edges}")

    # Every root/child slot has the prescribed inverse. Strict rank growth
    # forbids cycles, and equal colors permit whole-component flips.
    for c, i in enumerate(a[first:columns]):
        assert source[i] == color[i] == c and rank[i] == place[i] == 0
    predicted = bytearray(n)
    central, spread = Counter(), 1
    pos = forward + 2*edges
    for j in range(g):
        d = degree[j]
        assert reverse[j] == pos
        parent = a[pos]
        assert parent < n and not any(a[pos+2:pos+4*d:4]) and not any(a[pos+3:pos+4*d:4])
        for k in range(1, d):
            i = a[pos+4*k]
            predicted[i] = (d == 3)
            assert source[i] == r+j and place[i] == k
            assert rank[i] > rank[parent] and color[i] == color[parent]
        choices = 1 + d % 2
        masks = comb(d, d//2) * choices
        assert masks % 2 == 0
        central[masks//2] += 1
        spread *= choices
        pos += 4*d

    # Reconstruct maximal constant-color runs without using the span hints.
    budgets, zeros = Counter(), Counter()
    uses = clips = clips_zero = predicted_rows = improved = 0
    for j in range(g, g+u):
        d = degree[j]
        assert reverse[j] == pos
        lo, last, v, v0 = 0, -1, 0, 0
        while lo < d:
            c = color[a[pos+4*lo]]
            assert last < c
            hi = lo+1
            while hi < d and color[a[pos+4*hi]] == c:
                hi += 1
            hits = 0
            for k in range(lo, hi):
                b = pos+4*k
                assert a[b+2] == lo and a[b+3] == hi
                hits += predicted[a[b]]
            length = hi-lo
            uses += hits
            # Each child in a selected triple costs 8 instead of 9.
            v += length * (9*length - hits)
            v0 += 9 * length**2
            lo, last = hi, c
        budgets[max(27, v)] += 1
        zeros[max(27, v0)] += 1
        clips += v < 27
        clips_zero += v0 < 27
        predicted_rows += v < v0
        improved += max(27, v) < max(27, v0)
        pos += 4*d
    assert pos == len(a)
    print(f"Predicted variables={sum(predicted)}, occurrences={uses}, rows={predicted_rows}")
    print(f"Clipped rows (strictly below 27): predictions={clips}, zero={clips_zero}")
    print(f"Strictly improved budgets={improved}, binary coordinates={spread.bit_length()-1}")
    inputs = product(central) << r
    lhs = inputs**2 * 900**u
    rhs = spread**2 * 427**u
    for name, counts in (("zero", zeros), ("predictions", budgets)):
        bound = rhs * product(counts)
        k = log_interval(lhs, bound)
        print(f"{name}: {k} < log2 R < {k+1}, integer bits={lhs.bit_length()}/{bound.bit_length()}",
              flush=True)
        assert (k >= 0) == (name == "predictions")

    bases = primes(words(primes_path), n)
    # Equal cardinality plus a left inverse proves a bijection of occurrences.
    pos = forward
    for i, p in enumerate(bases):
        assert start[i] == pos
        z = 1
        for k in range(width[i]):
            j, t = a[pos], a[pos+1]
            assert j < g+u and t < degree[j]
            b = reverse[j]+4*t
            assert a[b] == i and a[b+1] == k
            z *= labels[j]
            pos += 2
        assert z == p**4 + 1
    assert pos == forward + 2*edges
    print("Independent packed certificate check passed")


if __name__ == "__main__":
    check(*sys.argv[1:])
