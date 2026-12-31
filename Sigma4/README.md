# The fourth-power divisor sum is not injective

[![Sigma4](https://github.com/Masahiro705/lean-problems/actions/workflows/sigma4.yml/badge.svg?branch=main)](https://github.com/Masahiro705/lean-problems/actions/workflows/sigma4.yml)

[Japanese proof](RESEARCH.md) · [Lean theorem](Sigma4.lean) · [Verification](VERIFICATION.md) · [Numerical data](data/)

Two distinct positive integers have the same sum of fourth powers of divisors.
The Lean theorem is existential.

```lean
theorem Sigma4.sigma_four_not_injective :
    ¬ Function.Injective (fun n : ℕ+ => ArithmeticFunction.sigma 4 (n : ℕ))
```

## A shared predictor

The 551,500 input primes generate distinct squarefree products. For each
prime $p$ the certificate lists factors of $p^4+1$. Two subsets that have
the same exponent in every row have equal divisor sums.

1. Keep the central one or two possible counts in each of 211,070 rows.
   [Geometry](S4Lean/Geometry.lean) counts the allowed inputs on a forest.
2. A [triple](S4Lean/Triple.lean) reports its majority sign. One third of
   this sign predicts each child's sign with mean squared error $8/9$.
   [Prediction](S4Lean/Prediction.lean) reuses these reports in other rows.
   [Tree flips](S4Lean/Repeated.lean) cancel cross terms between colors.
3. [Local](S4Lean/Local.lean) proves the diagonal case of arithmetic tensor
   geometry (ATG) used here. Take a direct sum over the reports, with a
   tensor product of Gaussian weights inside each block. Each weight can
   depend on every report. [Poisson summation](S4Lean/Shift.lean) keeps the
   [same bound](S4Lean/Theta.lean) at every real center.
4. [Comparison](S4Lean/Comparison.lean) gives one integer inequality.
   [Packed](S4Lean/Packed.lean) applies it and uses the [product identity](S4Lean/Products.lean)
   to prove non-injectivity for any accepted pair of arrays.

The [independent check](recheck.py) measures the squared ratio $R$ in the
Japanese proof. On the same input table the zero predictor gives
$2^{-414}<R<2^{-413}$. The majority predictor gives $2^{420}<R<2^{421}$.
The certificate requires $R>1$. There is no table of exponential weights,
fitted coefficient file or dependence on a statistical model.

## Build

Mathlib is the only direct Lean package dependency. All project sources are
here. The build does not fetch an ATG project or any earlier proof repository.
The [workflow](../.github/workflows/sigma4.yml) uses Linux x86-64, elan, Git,
Python 3 with NumPy, GCC/G++ with C++20, zstd and a separately pinned
con-leche binary from Lean 4.38.0-rc2 on PATH.

```sh
cd Sigma4
lake exe cache get $(awk '/^(public )?(meta )?import Mathlib\./ {print $NF}' S4Lean/*.lean | sort -u)
lake build
lake env bash audit.sh full
```

The default target builds the implication for arbitrary strings.
The full audit builds fresh Lean modules, converts the input data, checks the
exact arrays, and builds the two unconditional declarations. Use `theory`
instead of `full` for the general proof and its transitive replay alone.

There is one `native_decide` evaluation. The [audit record](VERIFICATION.md)
distinguishes the transitive checks from the final module check, which
trusts imports. Python independently rechecks the numerical data.

## Sources

The numerical inputs and the forest construction draw on
[magna's work](https://github.com/magna2645/sigma4-noninjectivity/tree/9c7f0b21626408b94371b42453cdb8e48aa37bdc)
and [Yuuki Miwa's preprint and data](https://hexagonmath.org/2612.11545v1).
See [data provenance](data/README.md) and the [previous integer-weight proof](https://github.com/Masahiro705/lean-problems/tree/37e1f2e5565818aad40212c335283735e98fd4ee/Sigma4).
The local functional follows Definitions 1.1–1.2 of
[Simultaneous adelic comparison and arithmetic tensor geometry](https://mathcommunity.github.io/oai-math-revised/papers/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf).
The [proof notes](RESEARCH.md) give the normalization and prove the specialization from scratch.
