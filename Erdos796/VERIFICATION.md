# Verification record · Erdős #796

[Source at the audited revision](https://github.com/Masahiro705/lean-problems/tree/6a65592aa19ce75b66862769bbccf302654b4d1b/Erdos796) · [GitHub Actions run](https://github.com/Masahiro705/lean-problems/actions/runs/52570081566) · [Workflow](../.github/workflows/erdos796.yml)

The run completed on December 30, 2026 (JST). It built the Γ project and [regression tests](Gamma796/Tests.lean), checked the declarations in [Audit.lean](Audit.lean), compared the generated 150-index witness with the committed source, and checked a generated 55-index witness using Lean. The five Python tests passed. The independent arithmetic checker replayed all five JSON files with expanded fibres.

| Item | Observed value |
|---|---|
| Git revision | `6a65592aa19ce75b66862769bbccf302654b4d1b` |
| Lean | `Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)` |
| Mathlib | [v4.37.1](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) |
| Build | `lake build Gamma796 Gamma796.Tests` |
| Declaration audit | `lake env lean --trust=0 Audit.lean` |
| Axiom reports | 31 of 31 passed |
| Upstream scope | 16 modules ported from [Gajjala's development](https://github.com/rishigajjala/erdos-796-lean/tree/37f72e245ffec2bc31326d2388547f05ab02f13c/Erdos796) |

This record covers the files and commands above. The remaining 59 upstream modules are outside this build. No independent external proof checker or peer review is claimed.

## Output from the declaration audit

The following lines are taken from the job log with timestamps removed.

```text
'Erdos796.prefixScore_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.prefixScore_le_Gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.FiniteCertificate.verify_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.FiniteCertificate.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.FiniteCertificate.scan_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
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
'Erdos796.Gamma_isGreatest' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.maximizer_card_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.maximizer_card_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.maximizer_excess_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos796.maximizer_excess_hits' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Reproduce the checks

From the repository root, with elan and Python 3.10 or later installed, run the following commands.

```sh
cd Erdos796
lake exe cache get
bash audit.sh
python3 scripts/upper.py
python3 search/emit_lean.py search/J150.json | diff -u Gamma796/Witness150.lean -
(cd search && python3 -m unittest -v && python3 search.py check J*.json --expanded)
```

See [the project guide](README.md) to run a generated witness separately.
