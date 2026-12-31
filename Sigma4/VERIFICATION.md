# Verification record

[Final theorem](Sigma4.lean) · [Build steps](README.md#build) · [Workflow](../.github/workflows/sigma4.yml)

## Scope and trust

The statement has no hypotheses. Its proof uses a single compiled Boolean evaluation. There are no user-declared axioms or unfinished proofs in the compiled sources. On Lean 4.34.1, `native_decide` registers a generated axiom for the particular equality it has evaluated.

| Check | Local result | Trust boundary |
|---|---|---|
| [Six audited declarations](Audit.lean), including `Sigma4.Packed.noninj_of_check` | Lean accepted each one | `propext`, `Classical.choice`, `Quot.sound` |
| Independent replay of these six roots, including dependencies | `con-leche --verified` accepted 17,812 declarations | No native result imported |
| [Certificate evaluation](S4Lean/Evaluation.lean) | The complete Boolean reduced to true by `native_decide` | `propext` and `Sigma4.checked._native.native_decide.ax_1_1` |
| [Two forms of non-injectivity](FinalAudit.lean) | Both exact types and axiom sets checked | Three standard axioms plus the same generated axiom |
| [Independent Python price calculation](recount.py) | All 1,754,380 columns accounted for, gap 2,872,018 | Integer cross-check of charges and color order only |

The implication is quantified over **arbitrary** pairs of arrays of strings. The kernel proof covers the prime certificates for input bases, distinctness, the sparse incidence checks, the forest, the weights, and conversion to the actual divisor sum. The independently replayed implication says that if the check is true, the divisor sum fails to be injective. The checker is not asked to accept a native axiom in this replay. The final application needs the compiled evaluation of the particular arrays. It therefore does not have a three-axiom-only verification.

## Reproduction

The Lean compiler is 4.34.1 (`5045d0056413266e57c625dcd7c365b10e377c52`). Mathlib is pinned at [d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). The independent checker is the Linux x86-64 binary from Lean 4.38.0-rc2. The [workflow](../.github/workflows/sigma4.yml) checks its SHA-256 and uses its direct reader for 4.34.1 modules. The local audit used a pre-existing Mathlib build and compiled the missing Lucas primality module from source. CI begins with a clean checkout.

[prepare.py](prepare.py) fetches [magna’s pinned revision](https://github.com/magna2645/sigma4-noninjectivity/tree/9c7f0b21626408b94371b42453cdb8e48aa37bdc) and materializes 14 modules under `S4Lean/`. These generated sources are ignored by Git. An existing checkout at this exact revision can be supplied with the `SIGMA4_SOURCE` environment variable. All 14 sources, the four new theory modules, the evaluation, and the final theorem are compiled locally. No downloaded proof objects from the upstream project enter the build.

The upstream converter still writes its original binomial charges. The adapted Lean reader discards those entries on every quadratic column. The pointwise test and the price used in the total both read [the new Lean table](S4Lean/Charges.lean). The [independent recount](recount.py) also recomputes these charges, ignoring the binomial values printed by the converter.

| Generated binary | Bytes | SHA-256 |
|---|---:|---|
| `proof.bin` | 699,079,460 | `4e3d6d700450d19d1914a1e93719ceec3b5bf32dfa0905de61afea790401d600` |
| `pratt.bin` | 278,667,848 | `e4bb1b010e2a942ecc9509a0f4d619588e4a90e0a717b46d4104c6f3b406c651` |

The 3,515,085 bases use 6,271,057 primality records with 34,796,591 references. The two files are embedded as 42 and 17 printable chunks respectively. The hashes identify the build inputs. Lean evaluates the checker on the actual strings.

Each invocation of [audit.sh](audit.sh) writes fresh objects and reports into a separate `build/check.*` directory. The reports are matched against fixed axiom sets by [audit_axioms.py](audit_axioms.py). The three default Lake targets build the standalone estimates only. Use the full audit command to produce the final theorem.
