# Verification record

[Proof](GaussSecond/Reciprocity.lean) · [Exact type checks](Audit.lean) · [Reproduction](README.md#build) · [Workflow](../.github/workflows/gauss-second.yml)

## Environment and procedure

The Lean version is 4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52`. The [dependency lock](lake-manifest.json) pins [Mathlib v4.34.1](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) and its transitive packages. The independent checker is the Linux x86-64 `con-leche` executable from Lean 4.38.0-rc2, SHA-256 `ffc7a69740a5c2c53a9a580221adf0b5cb3ce405679e312a356e42f16492a621`.

The local run used Lake package path overrides for the preinstalled dependencies. All previous GaussSecond build products were removed from the build path before `bash audit.sh --replay`. CI starts with a clean checkout and checks the Git revisions against the lock. The proof sources and audit scripts are identical in the two modes.

| Check | Local result |
|---|---|
| Lake build | Passed, 2,200 jobs including dependencies and cache hits |
| Public statements | Seven explicit examples typechecked, including the standard product formula, signed form, odd composite implication, three supplements and general count |
| Axioms | All 45 public theorems passed. Only `propext`, `Classical.choice` and `Quot.sound` occur in the union |
| Main proof | 20,900 reachable declarations, including 34 of the public theorems |
| All public proofs | 21,022 reachable declarations from 843 modules, covering all 18 local proof modules |
| Import audit | 3,679 modules including 10 under `Mathlib.NumberTheory` |
| Character audit | 43 reachable declarations from Mathlib’s Legendre symbol directory, including private generated dependencies |
| Independent replay | `con-leche: accepted 20263 declarations (--verified)` for all 45 roots in a single run |

The checker counts exported kernel records, while the reachability pass counts Lean declaration names, including individual inductive, constructor and recursor names. The counts serve different checks. No `--trusted`, `--trusted-search-path`, pre-assumed Mathlib theorem, compiled numerical certificate or project axiom is used for replay.

## Excluding circularity

1. [Reachability.lean](scripts/Reachability.lean) imports the entire built project with private declarations available. It walks the type and value of each reachable declaration, including opaque bodies, and follows inductive families, constructors and recursor rules. It fails on a missing declaration, unknown module or unexpected axiom. The walk starts once at `GaussSecond.quadratic_reciprocity` and once at the full list of 45 public roots.
2. [The policy check](scripts/audit.py) examines the entire import closure first. The only modules under `Mathlib.NumberTheory.LegendreSymbol` are `Basic`, `QuadraticChar.Basic` and `ZModChar`. The module defining Mathlib's reciprocity theorem is absent. Any theorem that depends on it would have to import its defining module transitively.
3. A separate check compares all reachable declarations from those three modules, including generated private lemmas, with [the reviewed list](scripts/characters.tsv). It allows elementary quadratic-character arithmetic, including the finite-field power criterion used for multiplicativity. It excludes existing reciprocity statements, Gauss sums, the Gauss–Eisenstein lemmas and prepackaged supplements. In particular `legendreSym.at_neg_one` is available in `Basic` but absent from the proof.
4. The search separately recovers the known path from `legendreSym.at_neg` to `legendreSym.at_neg_one`. The policy must reject this dependency. This control is outside the proof roots. Injecting the forbidden module, the pre-existing reciprocity name, the minus-one supplement or `sorryAx` into copies of the audit data also failed the local tests.
5. The main closure must reach the composition formula, reduction, the Pell and descent arguments, the two genus restrictions, the three-form argument and the signed law. It may not reach the supplements for two. The general group count is a separate root. These checks distinguish the asserted mathematical route from an unused development alongside an unrelated proof.
6. [audit.sh](audit.sh) also checks all axiom reports and passes every public theorem explicitly to the independent checker. The compiled proofs of their dependencies are replayed with no trusted package boundary.

The outputs are `.lake/gauss-audit/axioms.log`, `reachable.tsv` and `replay.log`. In `reachable.tsv` the tags `main` and `other` distinguish the main theorem’s closure from the additional declarations required for the other public theorems. CI retains these files as an artifact. The proof and documentation were developed with AI assistance. The checks certify formal derivability. The historical correspondence and the specialization of the class-group argument are explained in [the Japanese notes](RESEARCH.md).
