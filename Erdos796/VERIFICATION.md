# Verification record · Erdős #796

## Continuous verification

The [workflow](../.github/workflows/erdos796.yml) uses a separate fresh runner for each target. Each job verifies the package revisions against the manifest, checks the import graph and source policy, builds the target, checks its axiom reports and runs an independent replay. The three jobs can finish independently. All must pass for the [workflow badge](https://github.com/Masahiro705/lean-problems/actions/workflows/erdos796.yml) to be green.

| Target | Audit file | Replay roots |
|---|---|---:|
| `Gamma796` | [Audit.lean](Audit.lean) | 47 |
| `Erdos796.FullProof` | [AuditFull.lean](AuditFull.lean) | 17 |
| `Erdos796.ImprovedProof` | [AuditImproved.lean](AuditImproved.lean) | 28 |

The [axiom checker](scripts/check_axioms.py) and [replay script](scripts/replay.py) read the same `#print axioms` lines. Both reject an empty list or duplicate names. Lean 4.37.1 produces version 4 `.olean` files. The bundled `con-leche` reads version 2 directly, so the replay uses the same toolchain’s [leanexport](https://github.com/leanprover/lean4/blob/v4.37.1/src/LeanExport.lean) to write a temporary NDJSON file. The command `leanexport TARGET -- NAME ...` exports the selected theorems together with their transitive dependencies, including those outside the project.

The script checks that every requested name appears as a theorem with a proof in that file. It then runs `con-leche --verified` on the complete, unmodified export and deletes the temporary file. A failed export, missing root or checker error fails the job. Counts can overlap between jobs. The import graph check separately measures local module coverage.

For a local run, follow the [target commands](README.md#choose-a-build). CI separates the build and audit from the replay with `bash audit.sh TARGET` followed by `bash audit.sh --only-replay TARGET` on the same runner. Use `bash audit.sh --replay TARGET` to run both together. The Γ job also checks the finite data, and the improved proof job checks the default build.

## Certified clique-envelope optimization (1 January 2027 JST)

The [LP-002 proof and benchmark](ENVELOPE-JA.md) keeps the original finite
reference enumerator. Four new modules establish the exact optimizer
equivalence, branch-and-bound correctness, isolated-prime reduction and
complete bit-set compatibility checking. The full executable rational
approximation is equal to its earlier reference expression at all precisions.
The Γ audit includes 13 new roots, and the improved target checks the
reference equality for the full rational approximation. The executable
regression runs at cutoffs through 9; the universal proof of correctness
is separate from the observed numerical outputs. The source policy checked
119 Lean files, 115 in the combined target.

| Target | Lake jobs | Axiom reports | con-leche verified declarations |
|---|---:|---:|---:|
| Gamma796 | 7,374 | 47 | 43,947 |
| Erdos796.FullProof | 8,387 | 17 | 75,577 |
| Erdos796.ImprovedProof | 8,456 | 28 | 76,960 |

All 92 reports are within the standard three axioms; the existing five
Mertens integer certificate roots remain axiom-free. Counts include
transitive dependencies and can overlap. The same-output Lean timings
(J=4 and J=5) and exploratory Python timings are documented separately.

## Certified Mertens approximation (31 December 2026 JST)

The complete local `bash audit.sh --replay` run on the pinned Lean 4.37.1
and Mathlib revisions succeeded for all three targets. The source-policy
check covered 115 Lean files, 111 in the combined target.

| Target | Lake jobs | Axiom reports | con-leche verified declarations |
|---|---:|---:|---:|
| Gamma796 | 7,364 | 34 | 43,791 |
| Erdos796.FullProof | 8,387 | 17 | 75,577 |
| Erdos796.ImprovedProof | 8,448 | 27 | 76,835 |

The exact prime list (309 entries through 2048) and five integer
certificate theorems in `MertensNumericalCertificate` depend on no
axioms. Every other audited root uses at most the three usual axioms
`propext`, `Classical.choice`, `Quot.sound`. The mathematical identity,
prime-power series, error bound, certified interval and full rational
approximation are all among the verified roots; no compiler-generated
axiom is used. As an independent arithmetic cross-check, exact Python
integers reproduced all four scaled sums and the prime count. The
Lean proof establishes the strict bounds independently of Python.

## Earlier build and axiom audit

[Audited source](https://github.com/Masahiro705/lean-problems/tree/f8f7c7b3a837316befd6d0f0f1035b79d1f57e5c/Erdos796) · [GitHub Actions](https://github.com/Masahiro705/lean-problems/actions/runs/52576959661) · [Workflow](../.github/workflows/erdos796.yml)

All three builds passed on December 30, 2026 (JST). The audit checked **61 declarations**. No report contained an assumption outside `propext`, `Classical.choice` and `Quot.sound`.

| Target | Local proof modules including the target | Audit file | Reports |
|---|---:|---|---:|
| `Gamma796` | 30 | [Audit.lean](Audit.lean) | 34 |
| `Erdos796.FullProof` | 90 | [AuditFull.lean](AuditFull.lean) | 17 |
| `Erdos796.ImprovedProof` | 106 | [AuditImproved.lean](AuditImproved.lean) | 10 |

## Environment and coverage

- The audited revision is `f8f7c7b3a837316befd6d0f0f1035b79d1f57e5c`.
- The runner reported `Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)`.
- Mathlib is pinned to [58f6e1a](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). The [manifest](lake-manifest.json) fixes transitive dependencies.
- The full proof reaches all 75 module names from [Gajjala's project](https://github.com/rishigajjala/erdos-796-lean/tree/37f72e245ffec2bc31326d2388547f05ab02f13c/Erdos796), two shared or adapted local modules and 13 modules from [PrimeNumberTheoremAnd](PrimeNumberTheoremAnd/). The improved proof also reaches the entire Γ target and the sharper estimates for both constants.
- [Source checks](scripts/check_sources.py) inspect 110 Lean files, including the tests and audit entry points. They check imports and reject proof placeholders, added axioms and native evaluation shortcuts. [The audit script](audit.sh) runs `lake env lean --trust=0` on each audit file. [Report validation](scripts/check_axioms.py) compares every requested declaration with its Lean output.
- The declarative results below include transitive proof dependencies. That earlier run predates the independent replay. Neither check constitutes peer review.

## Regression and arithmetic tests

The [Lean tests](Gamma796/Tests.lean) cover ordering, diagonal products, equal cutoffs, invalid families, signed scores at zero and a small exact optimum. CI regenerated the 150-index witness byte for byte, checked the 55-index example in Lean, ran five Python tests and checked all five JSON witnesses with expanded fibres. The [upper-bound calculation](scripts/upper.py) independently recomputes the finite arithmetic.

## Reproduce the current checks

From the repository root with elan and Python 3.10 or later, run

```sh
cd Erdos796
lake exe cache get
bash audit.sh --replay
lake build
python3 scripts/upper.py
python3 search/emit_lean.py search/J150.json | diff -u Gamma796/Witness150.lean -
(cd search && python3 -m unittest -v && python3 search.py check J*.json --expanded)
```

The [project guide](README.md) lists individual build and audit commands. The [search guide](search/README.md) includes the generated 55-index example.

## Lean output from the earlier axiom audit

The following reports are taken from the job log with timestamps removed.

### Gamma796

```text
'Erdos796.hasSum_cofactorTerm_canonicalExtension' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.prefixScore_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.prefixScore_le_Gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.FiniteCertificate.verify_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.FiniteCertificate.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.FiniteCertificate.scan_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.FiniteCertificate.productRepCount_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.FiniteCertificate.blocks_compatible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.lower25' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.lower150' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.prefixScore_add_squares' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.finiteOptimum_lt_Gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.finiteOptimum_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.finiteOptimum_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.finiteOptimum_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.Gamma_eq_sup_finiteOptimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.finiteOptimum_error' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.finiteOptimum_sixthPower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.Enumeration.cast_optimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.Enumeration.approx_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.cofactorValue_le_prefix_add_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.Gamma_lt_31_div_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.lower_improved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.Gamma_bounds_improved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.Enumeration.Gamma_eq_series' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.Enumeration.series_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.Enumeration.eq_Gamma_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.Gamma_attained_by_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.Gamma_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.Gamma_isGreatest' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.maximizer_card_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.maximizer_card_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.maximizer_excess_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.maximizer_excess_hits' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Erdos796.FullProof

```text
'MediumPNT' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.primeNumberTheorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.theta_sub_id_isBigO_log_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.primeCounting_sub_main_isBigO' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.meisselMertensConstant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.semiprimeAsymptotic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.baselineAsymptotic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.StructuralFiniteBound.structuralReduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.cofactorModelLimit_of_primeNumberTheorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.finite_cutoff_100_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.finite_cutoff_100_combined_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.mertensM_lt_933_div_1000' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.MertensM_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.Gamma_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.secondOrderConstant_lt_fifteen' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.hasSecondOrderConstant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.erdosProblem796' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Erdos796.ImprovedProof

```text
'Erdos796.seven_hundredths_le_mertensM' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.mertensM_lt_of_savings' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.mertensM_lt_twenty_one_fortieths' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.hasSecondOrderConstant_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.hasSecondOrderConstant_series' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.hasSecondOrderConstant_iff_approximations' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.secondOrderConstant_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.secondOrderConstant_rational_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.erdosProblem796_improved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.g3_eventually_between' depends on axioms: [propext, Classical.choice, Quot.sound]
```
