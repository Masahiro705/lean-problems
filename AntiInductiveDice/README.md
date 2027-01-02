# Anti-inductive dice: why exactly four rolls?

[![AntiInductiveDice](https://github.com/Masahiro705/lean-problems/actions/workflows/anti-inductive-dice.yml/badge.svg?branch=main)](https://github.com/Masahiro705/lean-problems/actions/workflows/anti-inductive-dice.yml)

Let the equally likely labelled faces of A and B be (1,1,4,4,5,6) and (0,1,2,6,6,6). Each player rolls independently n times and compares the two sums. For every positive integer n, A is more likely to win exactly when n=4; B is more likely to win at every other positive n. Ties are excluded from both events, not treated as a win or a loss.

- [Full probability statement](AntiInductiveDice/Result.lean): `only_four`, `all_other`; exact four-roll win counts 789540, 789407, 100669 ties.
- [Outcome model and reference evaluator](AntiInductiveDice/Core.lean): `mass_eq` and `fastDifference_eq` relate exact labelled outcomes to integer convolution.
- [Shift-and-add evaluator](AntiInductiveDice/Fast.lean): `fasterDifference_eq` proves the optimized evaluator agrees for **every** n.
- [Finite certificate](AntiInductiveDice/Finite.lean): all 1–31. [Rows](AntiInductiveDice/Rows.lean) are exact coefficient data; their successive convolution identities are kernel checked using the general evaluator.
- [Fourier identity](AntiInductiveDice/Fourier.lean): continuous trigonometric polynomial kernel, avoiding a singular integrand at the endpoints. [Bounds](AntiInductiveDice/PolynomialBounds.lean) are rational Bernstein certificates. [Local/far estimates](AntiInductiveDice/Tail.lean), [integration and positivity](AntiInductiveDice/Integral.lean): all n≥32.
- [Japanese derivation](PROOF-JA.md) · [Verification](VERIFICATION.md) · [Benchmarks](benchmarks/lean.csv).

## Asymptotic win gap

[Japanese proof and scope](ASYMPTOTICS-JA.md) · [Reproduction](VERIFY-ASYMPTOTICS.md)

For the original strict win probabilities, [Limit.lean](AntiInductiveDice/Limit.lean) proves the leading limit directly. [DiceExpansion.lean](AntiInductiveDice/DiceExpansion.lean) proves the second limit and a uniform remainder in `win_gap_second_limit` and `win_gap_remainder`.

$$
P(B\text{ wins})-P(A\text{ wins})
=\frac{1}{6\sqrt{2\pi}(61/6)^{3/2}\sqrt{n}}
\left(1+\frac{1666737}{1815848n}\right)+O(n^{-5/2}).
$$

For a centered, nondegenerate probability law on a maximal lattice $a+h\mathbb Z$, [Span.lean](AntiInductiveDice/Span.lean) provides the following theorems in `AntiInductiveDice.Edge.Lattice`. The support may be infinite. The win gap is the difference of the two open half-line probabilities of the convolution power.

| Absolute moment | Theorem | Conclusion for the gap multiplied by $\sqrt n$ |
|---|---|---|
| 3 | `leading` | Leading term with moving lattice correction, error $o(1)$ |
| 3 | `convergence` | A finite limit exists exactly when $2a/h\in\mathbb Z$ |
| 5 | `second` | Two terms, error $o(n^{-1})$ |
| 7 | `two_terms` | Two terms, error $O(n^{-2})$ |

[Inversion](AntiInductiveDice/Inversion.lean) proves the Fourier identity by Fubini. [Profile](AntiInductiveDice/Profile.lean) proves the Taylor estimate uniformly in the shift and scaled frequency. [Domination](AntiInductiveDice/Domination.lean) and [FourierDCT](AntiInductiveDice/FourierDCT.lean) control the full integral. [Period](AntiInductiveDice/Period.lean) proves the convergence criterion.

## Earlier work

Eldridge, de Oliveira and Shpilman, [The Paradox of Anti-Inductive Dice](https://arxiv.org/abs/2503.16306), 2025, study precisely these dice. Their Appendix B uses an explicit lattice Edgeworth estimate for n≥58117 and reports computer verification through 58116. This development is a direct Fourier proof without that asymptotic theorem or reliance on its finite verification. A prior November 2026 informal ChatGPT discussion of this pair used angular, Wallis and Gaussian bounds for n≥8. The present Lean proof uses rational Bernstein certificates and deliberately loose analytic constants; the 32-roll threshold is not claimed optimal. No priority or peer-review claim.

## Build

Lean v4.37.1 and the locked Mathlib revision in `lake-manifest.json`.

```sh
lake exe cache get $(awk '/^import Mathlib\./ {print $2}' AntiInductiveDice/*.lean | sort -u)
lake --log-level=error build
lake env lean --trust=0 Audit.lean
```

The dedicated CI downloads the pinned independent con-leche checker (Lean v4.38.0-rc2 release, SHA256 recorded in `audit.sh`), verifies sources, exact arithmetic cross-checks and named-root axiom reports, follows proof bodies and replays all named results using Lean's exporter in NDJSON format. No native computation axiom is used. To run locally with the same checker available first on PATH, use `bash audit.sh`. The generated row data and polynomial certificates can be regenerated with `python3 scripts/generate_rows.py` and `python3 scripts/generate_bounds.py` (SymPy required only for regeneration, not for Lean verification).
