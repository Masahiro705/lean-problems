# The fourth-power divisor sum is not injective

[![Sigma4](https://github.com/Masahiro705/lean-problems/actions/workflows/sigma4.yml/badge.svg?branch=main)](https://github.com/Masahiro705/lean-problems/actions/workflows/sigma4.yml)

[Proof in Japanese](RESEARCH.md) · [Verification](VERIFICATION.md) · [Numerical data](data/) · [Lean theorem](Sigma4.lean)

For distinct positive integers $m,n$ one can have
$\sum_{d\mid m}d^4=\sum_{d\mid n}d^4$.
The proof is existential. It gives neither an explicit pair nor a minimum.

    theorem Sigma4.sigma_four_not_injective :
        ¬ Function.Injective (fun n : ℕ+ => ArithmeticFunction.sigma 4 (n : ℕ))

## Proof

Each subset of 553,003 distinct primes gives a different squarefree product.
Its divisor sum is determined by the counts of the factors in the selected
values $p^4+1$. A factor label can even be composite. Lean checks each product
and the correspondence between the two incidence lists.

1. Restrict 211,070 counts to their one or two central values. A forest
   gives the exact number of admissible subsets by counting local masks.
2. For each of the other 101,062 counts, complement one tree at a time.
   [Repeated](S4Lean/Repeated.lean) cancels terms from different trees and
   bounds the remaining terms by the sum of squared color multiplicities.
3. [IntegerCounting](S4Lean/IntegerCounting.lean) proves a weighted
   pigeonhole principle by an elementary integer form of AM–GM.
   [Selection](S4Lean/Selection.lean) applies it to the forest.
   [Tests](S4Lean/Tests.lean) and [Bridge](S4Lean/Bridge.lean) connect
   integer inequalities for the actual counts to the general result.
4. The [concrete implication](S4Lean/Concrete.lean) uses the exact embedded
   arrays. The [evaluation](S4Lean/Evaluation.lean) discharges its premise.
   [Sigma4.lean](Sigma4.lean) states both the Mathlib and expanded versions.

This replaces the [3,515,085-prime proof](https://github.com/Masahiro705/lean-problems/tree/061ae3c6fd55b85c2f55b8491265b03798f67c36/Sigma4)
with an 84.27% smaller input set. All weight estimates use integer arithmetic.

## Build

Use a clean checkout on Linux x86-64 with elan, Git, Python 3 with NumPy,
GCC/G++ with C++20 and zstd. The workflow installs a separate con-leche
binary from Lean 4.38.0-rc2. Put that binary on PATH for the audit.

    cd Sigma4
    python3 prepare.py
    lake exe cache get $(awk '/^import Mathlib\./ {print $2}' S4Lean/*.lean | sort -u)
    lake build
    lake env bash audit.sh full

The default Lake target builds the proof for arbitrary arrays. The full
audit rebuilds the entire proof in a fresh directory, produces the data
modules and compiles the final theorem. Use theory in place of full to
stop after the general implication and its independent replay.

The proof uses one native_decide result. The checker replays the exact
implication and the two final declarations in separate passes. It cannot
transitively validate Lean's generated native axiom. [An independent
integer verifier](recheck.py) checks the complete packed witness in Python.
See the [trust boundary and audit record](VERIFICATION.md).

## Attribution

[prepare.py](prepare.py) extracts the arithmetic, primality, forest,
and sparse decoding lemmas from [magna's pinned Lean sources](https://github.com/magna2645/sigma4-noninjectivity/tree/9c7f0b21626408b94371b42453cdb8e48aa37bdc).
They are recompiled against the pinned Mathlib. Both numerical sources,
including [Yuuki Miwa's preprint](https://hexagonmath.org/2612.11545v1),
and the changes made to their data are described in [data/](data/README.md).
