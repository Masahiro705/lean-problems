"""Prepare a table of upper weights and embed the packed numerical witness."""
from array import array
from math import isqrt
from pathlib import Path
import sys

# The check uses only a lower bound on these values. Correct rounding is
# immaterial to soundness, but helps to satisfy the final size inequality.
S, L = 4096, 24

def weights():
    roots = []
    for r in range(S):
        b = 1 << (S*L - r)
        for _ in range(12):
            b = isqrt(b)
        roots.append(b)
    return array('I', ((roots[k % S] >> (k // S)) + int(k % S != 0)
                       for k in range(S*L)))

def run(where):
    if sys.byteorder != 'little' or array('I').itemsize != 4:
        raise ValueError("expected little-endian 32-bit words")
    with (where / "matrix.bin").open("ab") as f:
        weights().tofile(f)
    (where / "proof.bin").symlink_to("matrix.bin")
    (where / "pratt.bin").symlink_to("primes.bin")

if __name__ == "__main__":
    run(Path(sys.argv[1]))
