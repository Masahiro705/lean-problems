#!/usr/bin/env python3
"""Finite cofactor certificates for Erdős 796. Python 3.10+, standard library.

  python3 search.py check J025.json J055.json J150.json --expanded
  python3 search.py search --cutoff 55
  python3 search.py search --cutoff 150 --seed 810 > candidate.json

Search is heuristic. The checker is independent of its hypergraph and bitsets.
A block [r, B] gives U_j = {x in B : x <= j} through index r inclusive.
Output to stdout is JSON in search mode. Diagnostics go to stderr.
"""
import argparse
import json
import sys
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import isqrt, lcm
from pathlib import Path
from random import Random


def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))


def compatible(a, b):
    # The cofactor problem counts both orders, including the diagonal.
    return all(k <= 2 for k in Counter(x*y for x in a for y in b).values())


def verify(blocks, expanded=False):
    """Check each pair including self, then score in two different ways."""
    if not isinstance(blocks, list) or not blocks:
        raise ValueError("empty or malformed certificate")
    fibers, parents = [], []
    for stop, row in blocks:
        if type(stop) is not int or stop <= len(fibers):
            raise ValueError("endpoints must be strictly increasing positive integers")
        if not isinstance(row, list) or any(type(x) is not int or not 1 <= x <= stop for x in row):
            raise ValueError(f"invalid entry at endpoint {stop}")
        if sorted(set(row)) != row:
            raise ValueError(f"row at {stop} must be strictly increasing")
        parents.append(row)
        for j in range(len(fibers) + 1, stop + 1):
            fibers.append([x for x in row if x <= j])
    for kind, rows in [("parent", parents), ("fiber", fibers if expanded else [])]:
        for (i, a), (j, b) in combinations_with_replacement(enumerate(rows, 1), 2):
            if not compatible(a, b):
                raise ValueError(f"{kind}s {i} and {j} give three equal products")

    pi = last = 0
    head = Fraction(0)
    jumps = {}
    for j, row in enumerate(fibers, 1):
        pi += prime(j)
        excess = len(row) - 1 - pi
        head += Fraction(excess, j * (j + 1))
        if excess != last:
            jumps[j] = excess - last
        last = excess
    # For j > J adjoin precisely the new primes. The excess remains constant.
    total = head + Fraction(last, len(fibers) + 1)
    if total != sum(Fraction(delta, j) for j, delta in jumps.items()):
        raise ArithmeticError("telescoping check failed")
    return total, jumps


def conflicts(n, parents):
    """Forbidden subsets for one more parent in [1,n], encoded as bitmasks.

    In a cross product, three representations of m force three distinct first
    factors. For a self product, two distinct unordered factorizations of m
    suffice: at least one is off the diagonal. They use 3 or 4 vertices.
    """
    edges = set()
    for parent in parents:
        factors = defaultdict(list)
        for x in range(1, n + 1):
            for y in parent:
                factors[x*y].append(x)
        for xs in factors.values():
            edges.update(frozenset(t) for t in combinations(xs, 3))
    pairs = defaultdict(list)
    for x in range(1, n + 1):
        for y in range(1, x + 1):
            for z, w in pairs[x*y]:
                edges.add(frozenset((x, y, z, w)))
            pairs[x*y].append((x, y))
    # A 4-edge containing a forbidden triple adds no restriction.
    return sorted(sum(1 << (x-1) for x in edge) for edge in edges
                  if len(edge) == 3 or all(frozenset(t) not in edges for t in combinations(edge, 3)))


def decode(mask, n):
    return tuple(i + 1 for i in range(n) if mask & (1 << i))


def branch(n, parents, target):
    """Explore hitting sets of size <= n-target for the small search.

    Branch on deleting a vertex or permanently keeping it. Disjoint remaining
    edges require distinct deletions. On success retain every free vertex.
    """
    def visit(edges, keep, budget):
        if budget < 0:
            return
        if not edges:
            yield decode(keep, n)
            return
        weights = [0] * n
        pack = bound = 0
        for edge in edges:
            if not edge & pack:
                pack |= edge
                bound += 1
                if bound > budget:
                    return
            weight = 16 >> edge.bit_count()
            while edge:
                bit = edge & -edge
                weights[bit.bit_length()-1] += weight
                edge ^= bit
        bit = 1 << weights.index(max(weights))
        yield from visit([e for e in edges if not e & bit], keep ^ bit, budget - 1)
        forced, rest = 0, []
        for edge in edges:
            left = edge & ~bit
            if left.bit_count() == 1:
                forced |= left
            else:
                rest.append(left)
        yield from visit([e for e in rest if not e & forced], keep & ~forced,
                         budget - forced.bit_count())

    yield from visit(conflicts(n, parents), (1 << n) - 1, n - target)


def local(n, parents, steps, seed, bias=3):
    """Restarted independent-set search with single-vertex exchanges.

    Every edge has a bit position. lo and hi store the two bits of its current
    occupancy; triples start at one. If both bits are set, addition into that
    edge is forbidden. Increment and decrement update every incident edge at once.
    """
    rng = Random(seed)
    edges = conflicts(n, parents)
    bits = [1 << i for i in range(n)]
    rows = [sum(1 << k for k, edge in enumerate(edges) if edge & bit) for bit in bits]
    triples = sum(1 << k for k, edge in enumerate(edges) if edge.bit_count() == 3)
    chosen = lo = hi = 0

    def add(x):
        nonlocal chosen, lo, hi
        chosen |= bits[x]
        hi ^= lo & rows[x]
        lo ^= rows[x]

    def remove(x):
        nonlocal chosen, lo, hi
        chosen ^= bits[x]
        lo ^= rows[x]
        hi ^= lo & rows[x]

    def refill(start=0):
        nonlocal chosen, lo, hi
        chosen, lo, hi = 0, triples, 0
        take = [x for x in range(n) if start & bits[x]]
        rest = [x for x in range(n) if not start & bits[x]]
        rest.sort(key=lambda x: rng.random() - bias*x/n)
        for x in take + rest:
            if not (rows[x] & hi & lo):
                add(x)

    seen = set()
    best = 0
    for i in range(steps + 1):
        if i % 60 == 0:
            refill()
        else:
            order = [x for x in range(n) if not chosen & bits[x]]
            rng.shuffle(order)
            changed = False
            for x in order:
                blocked = rows[x] & lo & hi
                if not blocked:
                    add(x)
                    changed = True
                elif not changed:
                    # Remove one selected vertex common to all blocking edges.
                    opts = edges[(blocked & -blocked).bit_length()-1] & chosen
                    while opts:
                        bit = opts & -opts
                        opts ^= bit
                        y = bit.bit_length()-1
                        if blocked & rows[y] == blocked and chosen ^ bits[x] ^ bit not in seen:
                            remove(y)
                            add(x)
                            changed = True
                            break
            if not changed:
                members = [bit for bit in bits if chosen & bit]
                refill(chosen ^ sum(rng.sample(members, min(3, len(members)))))
        seen.add(chosen)
        if chosen.bit_count() >= best:
            best = chosen.bit_count()
            yield decode(chosen, n)


def extend(row, cap, parents):
    """Try primes directly; other parents may already contain larger integers."""
    for p in range(row[-1] + 1, cap + 1):
        if prime(p):
            trial = row + (p,)
            if compatible(trial, trial) and all(compatible(trial, q) for q in parents):
                row = trial
    return row


def small():
    # Reuse the three original parents through the prime extension at 19.
    parents = [(1, 2, 3), (1, 3, 4, 5, 6, 7), (2, 3, 5, 7, 8, 9, 10, 11, 13, 17, 19)]
    # Recorded search path: endpoint, target size, zero-based branch result,
    # prime extension cap. Vary the branch result to explore adjacent families.
    for n, target, rank, cap in [(42, 23, 4, 54), (33, 18, 1, 38),
                                  (27, 15, 1, 32), (20, 12, 0, 22), (55, 27, 0, 55)]:
        row = list(branch(n, parents, target))[rank]
        parents.append(extend(row, cap, parents))
    return parents


def large(seed, steps):
    parents = small()
    parents[-1] = extend(parents[-1], 75, parents[:-1])
    for i, n in enumerate((150, 130, 116, 100, 90, 78, 68)):
        widths = [max(bisect_right(row, j) for row in parents) for j in range(1, n+1)]
        scale = lcm(*range(1, n+2))
        weights = [scale // (j*(j+1)) for j in range(1, n+1)]

        def key(row):
            gain = sum(w * max(0, bisect_right(row, j) - widths[j-1])
                       for j, w in enumerate(weights, 1))
            return len(row), gain, row

        candidates = local(n, parents, steps if i == 0 else steps // 2, seed+i)
        row = max(set(candidates), key=key)
        if len(row) <= widths[-1]:
            continue
        cap = 149
        size = len(row)
        for j in range(n+1, 151):
            size += prime(j)
            if max(bisect_right(p, j) for p in parents) > size:
                cap = j - 1
                break
        parents.append(extend(row, cap, parents))

    # Fill the short gap between the two earlier anchor sizes, if possible.
    # Work on the clipped parents to avoid constraints from unused elements.
    blocks = compress(parents)
    parents = [tuple(row) for _, row in blocks]
    candidates = local(85, parents, steps * 2 // 3, seed, bias=1)
    row = max(candidates, key=lambda c: (len(c), -sum(c)))
    if len(row) > max(bisect_right(p, 85) for p in parents):
        parents.append(row)
    return parents


def compress(parents):
    """At each j take the largest restriction. Consecutive winners form blocks."""
    blocks = []
    winner = None
    for j in range(1, max(map(max, parents)) + 1):
        row = max(parents, key=lambda p: bisect_right(p, j))
        if row != winner:
            blocks.append([j, []])
            winner = row
        blocks[-1] = [j, [x for x in winner if x <= j]]
    return blocks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    check = commands.add_parser("check")
    check.add_argument("files", nargs="+", type=Path)
    check.add_argument("--expanded", action="store_true", help="also count every fiber pair")
    search = commands.add_parser("search")
    search.add_argument("--cutoff", type=int, choices=[55, 150], default=150)
    search.add_argument("--seed", type=int, default=810)
    search.add_argument("--steps", type=int, default=12000)
    args = parser.parse_args()
    if args.action == "check":
        for path in args.files:
            data = json.loads(path.read_text(encoding="utf-8"))
            total, jumps = verify(data, args.expanded)
            print(f"{path}  J={data[-1][0]}  blocks={len(data)}  score={total}  jumps={jumps}")
    else:
        if args.steps < 1:
            parser.error("--steps must be positive")
        blocks = compress(small() if args.cutoff == 55 else large(args.seed, args.steps))
        total, jumps = verify(blocks)
        print(f"J={blocks[-1][0]}  score={total}  jumps={jumps}", file=sys.stderr)
        print("[\n  " + ",\n  ".join(map(json.dumps, blocks)) + "\n]")


if __name__ == "__main__":
    main()
