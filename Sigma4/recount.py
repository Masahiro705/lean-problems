"""Independent integer check of the pricing argument, not of primality or factorization."""
from functools import lru_cache
from math import comb
from mmap import ACCESS_READ, mmap
from struct import Struct
import sys


def check(ok, message):
    if not ok:
        raise ValueError(message)


def quadratic(d):
    """Verify every outcome, even when this degree is absent from the table."""
    a = (185 + d // 2) // d
    shift = a * d**2 // 256
    penalties = [a * (2 * j - d)**2 for j in range(d + 1)]
    weights = [(512 - k % 256) << (shift - k // 256) for k in penalties]
    z = sum(weights)**256
    c = (z - 1).bit_length() + a * d - 256 * (shift + 9)
    lhs = z << (a * d)
    for k, w in zip(penalties, weights):
        check(c >= 0 and w > 0 and lhs <= w**256 << (c + k), "quadratic bound")
    return c


@lru_cache(None)
def central(d):
    m = comb(d, d // 2)**256
    c = 256 * d - (m.bit_length() - 1)
    check(1 << (256 * d) <= m << c, "central bound")
    return c


@lru_cache(None)
def uniform(d):
    z = (d + 1)**256
    c = (z - 1).bit_length()
    check(z <= 1 << c, "uniform bound")
    return c


def recount(data):
    n, r, g, u = Struct("<4I").unpack_from(data)
    check((n, r, g, u) == (3515085, 1316435, 1004374, 750006), "header")
    # All offsets in the packed certificate count little-endian 32-bit words.
    columns = 4 + 6 * n + r
    pos = columns + 5 * (g + u) + 2 * 35897754
    check(len(data) == 4 * (pos + 2 * 35897754), "size")
    word, column = Struct("<I").unpack_from, Struct("<5I").unpack_from
    prices = {d: quadratic(d) for d in range(1, 193)}
    counts, totals = [0] * 3, [0] * 3
    for j in range(g + u):
        label, d, old, mode, offset = column(data, 4 * (columns + 5 * j))
        check(offset == pos and 1 <= d <= n, "column layout")
        pos += 2 * d
        check((mode == 2) == (j < g) and mode <= 2, "column class")
        if mode == 1:
            # The old binomial charge is ignored. Check distinct tree colors.
            check(d in prices, "degree outside quadratic table")
            c, prev = prices[d], -1
            for t in range(offset, pos, 2):
                i, = word(data, 4 * t)
                check(i < n, "row index")
                color, = word(data, 4 * (5 + 6 * i))
                check(prev < color, "non-increasing colors")
                prev = color
        else:
            if mode == 2:
                check(2 <= d <= 12, "selected degree")
                c = central(d)
            else:
                c = uniform(d)
            check(old == c, "stored central or uniform price")
        counts[mode] += 1
        totals[mode] += c
    check(4 * pos == len(data) and counts == [15689, 734317, 1004374], "counts")
    check(totals == [33572924, 527270836, 336145982], "charges")
    gap = 256 * n - sum(totals)
    check(gap == 2872018 and gap > 0, "strict budget")
    for mode, name in enumerate(["uniform", "quadratic", "central"]):
        print(name, "columns", counts[mode], "charge", totals[mode])
    print("total", sum(totals), "<", 256 * n, "gap", gap)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 recount.py proof.bin")
    with open(sys.argv[1], "rb") as f, mmap(f.fileno(), 0, access=ACCESS_READ) as data:
        recount(data)
