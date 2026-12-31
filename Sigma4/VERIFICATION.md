# Verification record

[Theorem](Sigma4.lean) · [Reproduction](README.md#build) · [Input data](data/) · [Workflow](../.github/workflows/sigma4.yml)

## Scope

`Sigma4.sigma_four_not_injective` has no premises. It refers to Mathlib's
`ArithmeticFunction.sigma 4` on positive integers. `Sigma4.not_injective`
uses the definitionally equal divisor sum. The proof gives existence and
does not compute a pair of colliding integers.

The generic proof includes the local diagonal tensor comparison, the shifted
Gaussian estimate, the calculation on three masks, the forest, table
decoding, primality and regrouping the products. All these Lean sources
are in this directory. Mathlib is the only direct Lake dependency.

| Stage | Result | Trust boundary |
|---|---|---|
| [General implication](Audit.lean) | 16 exact axiom sets. con-leche accepted 52,266 declarations | All selected roots and dependencies. Only `propext`, `Classical.choice` and `Quot.sound` |
| [Implication for the actual arrays](ConcreteAudit.lean) | con-leche accepted 52,282 declarations | Includes the actual data and all dependencies of the implication. Same three axioms |
| [Evaluation](S4Lean/Evaluation.lean) | Full Boolean test returned true | `propext` and one compiler-generated native axiom |
| [Final theorems](FinalAudit.lean) | Both types and all three axiom reports checked. con-leche accepted the two local declarations | Module mode trusts imports. Both final statements use the same single native axiom in addition to the three standard axioms |
| [Integer replay](recheck.py) | Independent Python verification passed | Reads both word arrays directly, checks primality, incidences, forest, predictions, budgets and both comparisons |

The three con-leche checks use `--verified`. The first two follow transitive
dependencies. Their counts overlap. The final check uses `--module Sigma4`.
A full transitive con-leche replay of the unconditional theorem is not
claimed. The checker does not certify the native result
`Sigma4.checked._native.native_decide.ax_1_1`. The separate Python check
does not remove the native compiler from the Lean trust boundary.

## Numerical regression test

Let $A$ be the allowed inputs, $B$ the central count box, $m$ the number
of residual rows, and $D_q$ nine times the row variance bound with a
minimum of 27. The exact comparison uses

$$
R=\frac{|A|^2 900^m}{|B|^2 427^m \prod_q D_q}.
$$

| Check on the same data | Numerator bits | Denominator bits | Strict bound from integer shifts |
|---|---:|---:|---|
| All predictions zero | 1,641,145 | 1,641,559 | $2^{-414}<R_0<2^{-413}$ |
| Majority predictions | 1,641,145 | 1,640,725 | $2^{420}<R<2^{421}$ |

The Lean test only needs the second numerator to exceed its denominator.
The independent check recomputes both intervals, without floating point.
It rejects a regression if either comparison changes direction. The first
line concerns the specified zero predictor and moment bound only.

- 551,500 distinct primes, largest 39,998,996,218,889. The Lucas table has
  1,040,409 rows and 5,654,961 references to earlier rows.
- 170,483 roots, 211,070 selected rows, 20,959 binary reports, 101,062
  residual rows and 5,772,239 factor occurrences.
- 14,873 triples, 29,746 predicted variables, 282,549 predicted occurrences
  in 53,706 residual rows. After clipping, 53,692 budgets strictly improve.
- 157,445,796 bytes for the matrix and 45,634,028 for the prime certificates,
  embedded as 10 and 3 strings. Digests in [data](data/) protect transport.
  Certificate acceptance is computed from the actual arrays.

## Environment

- Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52).
- [Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
- Linux x86-64 con-leche from Lean 4.38.0-rc2, SHA-256
  `ffc7a69740a5c2c53a9a580221adf0b5cb3ce405679e312a356e42f16492a621`.

The local audit used a pre-existing Mathlib cache with LucasPrimality built
from source. It compiled every project module in a fresh output directory.
CI starts with an empty project cache, checks package revisions against the
manifest, builds the default Lake target and runs the complete audit.
