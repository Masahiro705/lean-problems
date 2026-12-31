"""Independent exact replay of both packed witnesses using Python integers.

Usage: python3 recheck.py matrix.bin primes.bin
No Lean modules, encoder, weight generator, or external prime tables are used.
"""
from collections import Counter
from math import comb, prod
from pathlib import Path
import sys

S, L = 4096, 24
C, D = 72878, 2352610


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


def weights(w):
    """Prove the exact ceiling for one block by powering, then halve with rounding."""
    assert len(w) == L * S
    for k, b in enumerate(w[:S]):
        assert b > 0 and (b-1)**S < 1 << (L*S-k) <= b**S
    for k in range(S, L*S):
        assert w[k] == (w[k-S]+1)//2
    return w


def product(counts):
    return prod(value**copies for value, copies in counts.items())


def check(matrix_path, primes_path):
    a = words(matrix_path)
    n, r, g, u = a[:4]
    assert (n, r, g, u) == (553003, 171986, 211070, 101062)
    first = 4 + 6*n
    columns = first + r
    forward = columns + 5*(g+u)
    table = a[columns+3]
    w = weights(a[table:])
    bases = primes(words(primes_path), n)
    rank, color, source, place, width, start = (a[i:first:6] for i in range(4, 10))
    degree, hint, reverse = (a[columns+i:forward:5] for i in (1, 3, 4))
    labels = [a[c] + (a[c+2] << 32) for c in range(columns, forward, 5)]
    assert min(labels) > 1 and min(degree[:g]) >= 2 and min(degree[g:]) > 0
    edges = sum(width)
    assert edges == sum(degree) == 5787870
    assert table == forward + 6*edges and n == r + sum(degree[:g]) - g

    # Every root/child slot has the prescribed inverse. Strict rank growth
    # forbids cycles, and equal colors permit whole-component flips.
    for c, i in enumerate(a[first:columns]):
        assert source[i] == color[i] == c and rank[i] == place[i] == 0
    central, spread = Counter(), 1
    pos = forward + 2*edges
    for j in range(g):
        d = degree[j]
        assert reverse[j] == pos
        parent = a[pos]
        for k in range(1, d):
            i = a[pos+4*k]
            assert source[i] == r+j and place[i] == k
            assert rank[i] > rank[parent] and color[i] == color[parent]
        choices = 1 + d % 2
        masks = comb(d, d//2) * choices
        assert masks % 2 == 0
        central[masks//2] += 1
        spread *= choices
        pos += 4*d

    # Reconstruct maximal constant-color runs without using the span hints.
    costs, masses = 0, Counter()
    for j in range(g, g+u):
        d = degree[j]
        assert reverse[j] == pos
        lo, last, Q = 0, -1, 0
        while lo < d:
            c = color[a[pos+4*lo]]
            assert last < c
            hi = lo+1
            while hi < d and color[a[pos+4*hi]] == c:
                hi += 1
            for k in range(lo, hi):
                b = pos+4*k
                assert a[b+2] == lo and a[b+3] == hi
            Q += (hi-lo)**2
            lo, last = hi, c
        assert hint[j] == Q
        slope = (2955 + Q//2)//Q
        costs += slope*Q
        mass = 0
        for x in range(d+1):
            k = slope * (2*x-d)**2
            mass += w[k] if k < L*S else 1
        masses[mass] += 1
        pos += 4*d
    assert pos == table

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
    print(f"Forest roots={r}, selected={g}, residual={u}, factor occurrences={edges}")

    assert costs < C*S and D+C == u*L
    inputs = product(central) << (r+D)
    outputs = product(masses) * spread
    assert outputs < inputs
    print(f"Mean numerator={costs} < {C*S}, slack={C*S-costs}")
    assert inputs % spread == 0
    left, right = (inputs//spread).bit_length(), (outputs//spread).bit_length()
    print(f"After cancellation: input bits={left}, output bits={right}, gap={left-right}")
    print("Independent packed certificate check passed")


if __name__ == "__main__":
    check(*sys.argv[1:])
