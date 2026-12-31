# The fourth-power divisor sum is not injective

[![Sigma4](https://github.com/Masahiro705/lean-problems/actions/workflows/sigma4.yml/badge.svg?branch=main)](https://github.com/Masahiro705/lean-problems/actions/workflows/sigma4.yml)

[Proof in Japanese](RESEARCH.md) · [Verification and dependencies](VERIFICATION.md) · [Lean theorem](Sigma4.lean)

For some distinct positive integers $m,n$ one has $\sum_{d\mid m}d^4=\sum_{d\mid n}d^4$. The proof is existential. It gives no explicit pair and makes no claim about the smallest one.

```lean
theorem Sigma4.sigma_four_not_injective :
    ¬ Function.Injective (fun n : ℕ+ => ArithmeticFunction.sigma 4 (n : ℕ))
```

The corresponding statement with the divisor sum expanded is `Sigma4.not_injective`. The two propositions are definitionally equal in this Mathlib version.

## The simplification

Use [magna's fixed forest and factor table](https://github.com/magna2645/sigma4-noninjectivity/tree/9c7f0b21626408b94371b42453cdb8e48aa37bdc). On a column meeting each tree color at most once, write $X$ for the count of selected occurrences and $d$ for its degree. Flipping a tree cancels the mixed terms in $(2X-d)^2$, so the average square is $d$. The previous calculation of the full distribution can stop here.

- [Moment2](S4Lean/Moment2.lean) proves this identity using finite sums and permutations.
- [Quadratic](S4Lean/Quadratic.lean) turns a pointwise integer inequality and the single moment into a bound on the mean of $-\log w(X)$.
- [Charges](S4Lean/Charges.lean) proposes integer weights and tests them for all counts. [Sound](S4Lean/Sound.lean) connects each accepted test to the bound.
- [The adapter](prepare.py) reuses the arithmetic, forest, weighted counting and certificate arguments from the pinned revision. It removes the binomial distribution proof and replaces its test. Every imported Lean source is recompiled.

This trades numerical margin for simpler hypotheses. The total charge is $896{,}989{,}742 < 256\cdot 3{,}515{,}085$. Positivity of the difference suffices. No real-valued numerical integration or approximation to an entropy appears in the checker.

## Build

Use Linux x86-64, elan, Git, GCC/G++ with C++20 and GMP, Python 3 with NumPy, xz and zstd. Run the commands in this directory. The first block builds the three independent mathematical and computational components with Lean and Mathlib only.

```sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Algebra.Order.BigOperators.Ring.Finset Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
lake build
```

For the complete proof, put the `con-leche` binary from Lean 4.38.0-rc2 on PATH. The [workflow](../.github/workflows/sigma4.yml) installs the checker separately from the 4.34.1 toolchain used for the proof. Allow several GiB of temporary space for the certificate.

```sh
python3 prepare.py
lake exe cache get $(awk '/^import Mathlib\./ {print $2}' S4Lean/*.lean | sort -u)
lake env bash audit.sh full
```

Use `lake env bash audit.sh theory` for the implication from successful verification to non-injectivity, including independent replay. The full command additionally embeds all certificate strings, runs [one native evaluation](S4Lean/Evaluation.lean) and checks both statements against [the exact axiom list](audit_axioms.py). This last evaluation requires trust in the compiler. See [the verification record](VERIFICATION.md) for the boundary.

## Sources

- magna, [On the Non-injectivity of the Sum of Fourth Powers of Divisors](https://github.com/magna2645/sigma4-noninjectivity/tree/9c7f0b21626408b94371b42453cdb8e48aa37bdc), version 1.1.0. This is the source of the data, converters, and the Lean modules listed in [prepare.py](prepare.py).
- Yuuki Miwa, [Equal sums of fourth powers of divisors](https://hexagonmath.org/2612.11545v1). The comparison with a covariance approach motivates keeping only second moments. The proof here uses one forest and does not combine two data sets.
