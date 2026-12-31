# Verification record

[Class group](GaussSecond/Classical/Law.lean) · [Descent](GaussSecond/Reciprocity.lean) · [Reproduction](README.md#build) · [Workflow](../.github/workflows/gauss-second.yml)

## Environment and procedure

The Lean version is 4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52`. The [dependency lock](lake-manifest.json) pins [Mathlib v4.34.1](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) and its transitive packages. The independent checker is the Linux x86-64 `con-leche` executable from Lean 4.38.0-rc2, SHA-256 `ffc7a69740a5c2c53a9a580221adf0b5cb3ce405679e312a356e42f16492a621`.

The local run used Lake package path overrides for the preinstalled dependencies. All previous GaussSecond build products were removed from the build path. The combined `lake build` passed with 2,227 jobs including dependency cache hits. The two audit commands then ran separately. CI starts each job with a clean checkout and verifies the Git revisions against the lock.

| Local check | Proper classes | Prime-power descent |
|---|---:|---:|
| Entry point | `GaussSecond.Classical` | `GaussSecond` |
| Build jobs for the selected module | 2,211 | 2,199 |
| Type checks | [13 statements and 7 numerical cases](AuditClassical.lean) | [7 statements](Audit.lean) |
| Public theorem roots and axiom reports | 105 | 45 |
| Public roots reached by the product formula | 89 | 34 |
| Declarations reached by the product formula | 21,892 | 20,900 |
| Declarations across all roots | 22,059 | 21,022 |
| Modules containing those declarations | 873 | 843 |
| Project proof modules among them | 30 | 18 |
| All imported modules | 3,691 | 3,679 |
| Imports under `Mathlib.NumberTheory` | 10 | 10 |
| Reachable Legendre symbol declarations | 42 | 43 |
| Declarations accepted by `con-leche --verified` | 21,285 | 20,263 |

Both runs use only `propext`, `Classical.choice` and `Quot.sound`. The class group run covers 26 new proof modules and four shared modules for basic character arithmetic, lifting, reduction and the abstract group count. The 105 named roots come from the new files. The second run covers the public theorems in the shared modules as well. Both entry points are checked separately with `lean --trust=0` on their statement files and independent replay on their theorem roots.

The checker counts exported kernel records, while the reachability pass counts Lean declaration names, including individual inductive, constructor and recursor names. The counts serve different checks. No `--trusted`, `--trusted-search-path`, pre-assumed Mathlib theorem, compiled numerical certificate or project axiom is used for replay.

## Excluding circularity

1. [Reachability.lean](scripts/Reachability.lean) imports the selected entry point with private declarations available. It walks the type and value of each reachable declaration, including opaque bodies, and follows inductive families, constructors and recursor rules. It fails on a missing declaration, unknown module or unexpected axiom. For each route, it computes the closure of the product formula and the union over every public theorem root.
2. [The policy check](scripts/audit.py) examines the entire import closure first. The only modules under `Mathlib.NumberTheory.LegendreSymbol` are `Basic`, `QuadraticChar.Basic` and `ZModChar`. The module defining Mathlib's reciprocity theorem is absent. Any theorem that depends on it would have to import its defining module transitively.
3. A separate check compares all reachable declarations from those three modules, including generated private lemmas, with [the reviewed list](scripts/characters.tsv). The class group proof also excludes the natural-number specialization of `legendreSym.eq_one_iff`. The list allows elementary quadratic-character arithmetic, including the finite-field power criterion used for multiplicativity. It excludes existing reciprocity statements, Gauss sums, the Gauss–Eisenstein lemmas and prepackaged supplements. In particular `legendreSym.at_neg_one` is available in `Basic` but absent from the proof.
4. The search separately recovers the known path from `legendreSym.at_neg` to `legendreSym.at_neg_one`. The policy must reject this dependency. This control is outside the proof roots. Injecting the forbidden module, the pre-existing reciprocity name, the minus-one supplement or `sorryAx` into copies of the audit data also failed the local tests.
5. For proper classes, the import list excludes the descent modules and all earlier reciprocity results. The main closure must contain the proper equivalence and lattice lemmas, the composition rule, the Pell parametrization, both counts of normal forms and the complete character bound. For descent, it must contain the prime-power composition, reduction, Pell and descent arguments and both special genus restrictions. Both proofs must reach their own three-form argument and signed law, without using the supplements for two.
6. [audit.sh](audit.sh) checks every axiom report and passes every public theorem explicitly to the independent checker. Dependencies are replayed with no trusted package boundary.

## Checking the use of art. 261

For the class group proof the graph exporter additionally records references **from declaration bodies** between local declarations. Merely mentioning a theorem in a statement cannot supply such an edge. The audit requires six paths from `GaussSecond.ClassicalProof.quadratic_reciprocity`. Each of the following two branches must reach all three endpoints in the table.

- The implication for an odd modulus passes through `first_one`, `one_way`, `signed_leading`, `prime_character` and `prime_limit`.
- The case of two primes congruent to three modulo four passes through `three_forms` and `pair_limit`.

Both branches pass through `projection_limit`, `complete_limit` and `genus_limit`.

| Calculation | Required continuation |
|---|---|
| Multiplicity of the normal forms | `ambiguous_count` → `count_by_classes` → `marks_per_class` → `normal_fiber` |
| Number of normal forms | `ambiguous_count` → `normal_count` → `unitary_card` |
| Counting squares in the class group | `GaussSecond.genus_bound` → `GaussSecond.square_count` |

Additional negative tests on local copies of the class group graph rejected an import of the descent entry theorem's module and deletion of the edge from `complete_limit` to `genus_limit`. The checker also rejected an injected reciprocity module, `legendreSym.at_neg_one` and `sorryAx` separately.

## Reproducing the checks

Follow the [installation instructions](README.md#build). Run `bash audit.sh --classical --replay` and `bash audit.sh --replay` from this directory. CI archives `axioms.log`, `reachable.tsv` and `replay.log` separately for each route. The tags `main` and `other` distinguish the main closure from the extra declarations required by the other roots. In the class group artifact, `edge` records body references and `proof-paths.txt` gives all six paths with their private intermediate declarations.

The proof and documentation were developed with AI assistance. The checks certify formal derivability. The mathematical correspondence with Gauss and the modern replacements are explained in the notes for [proper classes](CLASSICAL-JA.md) and [descent](RESEARCH.md).
