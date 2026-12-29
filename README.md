# Lean Problems

[Problem catalogue](PROBLEM.md) · [History](history.md) · [Builds and audits](https://github.com/Masahiro705/lean-problems/actions)

This collection follows mathematical problems through successive proofs, computations and revisions in Lean 4. Each entry identifies the exact statement checked, the earlier work it uses and the questions that remain.

## December 30, 2026

### [Erdős #796 · Multiplicative representations](Erdos796/)

[![Lean 4.37.1](https://github.com/Masahiro705/lean-problems/actions/workflows/erdos796.yml/badge.svg?branch=main)](https://github.com/Masahiro705/lean-problems/actions/workflows/erdos796.yml)

How much can a finite construction tell us about an infinite optimum? In the cofactor model for Erdős #796, **every finite certificate admits a strict improvement**, yet an infinite compatible family attains the optimum.

The current bounds on the variational constant are

$$
\frac{99669818685162109}{157219998774599250}
< \Gamma < \frac{31}{8}.
$$

The lower endpoint is about 0.6339512750. The upper endpoint is 3.875. The proof also gives a series of computable nonnegative rational terms and a bound on the remainder. Finding a practical way to evaluate the constant to high precision remains open in this project.

[Mathematical statement](PROBLEM.md#erdos796) · [Lean theorems](Erdos796/Gamma796/Bounds.lean) · [Verification record](Erdos796/VERIFICATION.md) · [Proof notes in Japanese](Erdos796/RESEARCH.md) · [Search data](Erdos796/search/) · [Version history](history.md)

## Reproduce the result

With [elan](https://github.com/leanprover/elan) and Python 3.10 or later installed, run these commands from the repository root.

```sh
cd Erdos796
lake exe cache get
bash audit.sh
```

The project pins Lean and Mathlib separately. Its [audit](Erdos796/Audit.lean) lists the declarations checked for axiom dependencies. To start with the short certificate, build `Gamma796.Witness25` on its own.

## Reading the collection

The [catalogue](PROBLEM.md) separates the original question from the claim made here. A computation can suggest a candidate, a Lean theorem can certify its value, and a separate argument may still be needed for optimality. The [history](history.md) records changes to those claims and links to earlier versions, including corrections.

Source credits appear with each entry. The work here uses AI assistance for research, code and exposition. A successful build establishes a formal statement under its recorded assumptions. Priority and interpretation require separate mathematical review.
