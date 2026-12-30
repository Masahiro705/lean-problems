# Fermat’s Last Theorem via arithmetic tensor geometry

[![FLT](https://github.com/Masahiro705/lean-problems/actions/workflows/flt.yml/badge.svg?branch=main)](https://github.com/Masahiro705/lean-problems/actions/workflows/flt.yml)

[Catalogue](../PROBLEM.md#flt) · [Japanese proof notes](RESEARCH.md) · [Checks](VERIFICATION.md) · [Module correspondence](SOURCES.tsv) · [Source credits](NOTICE)

The public entry point is [FLT.lean](FLT.lean). The theorem uses Mathlib’s definition of Fermat’s Last Theorem over the natural numbers. It has no hypotheses.

```lean
import FLT

#check (fermatLastTheorem : FermatLastTheorem)

example : ∀ n : ℕ, 3 ≤ n → ∀ x y z : ℕ,
    0 < x → 0 < y → 0 < z → x^n + y^n ≠ z^n :=
  fun n hn x y z hx hy hz => fermatLastTheorem n hn x y z hx.ne' hy.ne' hz.ne'
```

## Build

Run these commands from the repository root with [elan](https://github.com/leanprover/elan) installed.

```sh
cd FLT
lake exe cache get
bash audit.sh --replay
```

Both Lean and Mathlib are pinned to `v4.38.0-rc2`. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/3b556f815b813d7d43e156c4ffc2c07abb413ce0) is the only direct package dependency. Lake resolves its own dependencies from [the lockfile](lake-manifest.json). All ATG sources are in this directory. The build needs no separate ATG project, proof download, generator, Python script or precompiled FLT files.

For a smaller machine, set `export LEAN_NUM_THREADS=2` before building. The standard build also checks the optional optimality theorem. Use `lake build +FLT` for the main theorem alone. The command above runs the full CI audit, including independent replay of both theorems and their dependencies with the bundled `con-leche` checker. Use `bash audit.sh` for a local run without replay.

## Start with the contradiction

For a primitive solution $x^p+y^p=z^p$, the height calculation and the elementary argument meet at the following thresholds.

| Case | Upper bound | Contradiction |
|---|---|---|
| $p=5$ | $z^5<2^{70}$ | A nonzero solution of the relevant linear congruences would have a coordinate of size at least $24504$, while $z<16384$. |
| Odd $p\ge 7$, odd $z$ | $z^p<2^{47}$ | One of $z-x,z-y$ is a positive multiple of $2^p$, so $z>128$. |
| Odd $p\ge 7$, even $z$ | $z^p<2^{40}$ | $2^p$ divides $x+y<2z$, so $z>64$. |

The last two cases use a single [parity argument](FLT/Parity.lean) with no list of exponents or test primes. The [fifth-power argument](FLT/Fifth.lean) retains a finite residue check modulo 101 using kernel evaluation. Mathlib supplies the cases 3 and 4, the exponent reduction and the coprime reduction.

## Read the proof in stages

| Entry point | What it establishes |
|---|---|
| [Reduction](FLT/Reduction.lean) | Derives FLT from the four-terminal obstruction. This is the shortest route to the mathematical structure of the argument. |
| [Obstruction](FLT/Obstruction.lean) | Proves `noCrossing` from the diagonal argument, discharging the remaining input to the reduction. |
| [Spectral inequality](FLT/ATG/Spectral/Bounds/Inequality.lean) | Translates the obstruction into an inequality over totally complex Galois number fields. |
| [Cyclic bridge](FLT/Cyclic/Bridge.lean) and [local estimates](FLT/Cyclic/LocalEstimate.lean) | Specialize the inequality to both signs of the square root of a rational ratio. |
| [Gain](FLT/Cyclic/FiberGlobal.lean) and [parameters](FLT/Height/Parameters.lean) | Choose the slope and the loss at 2 using the exponent and parity. |
| [Height](FLT/Height.lean) | Proves the three bounds in the table using one general argument. |
| [Optimality](FLT/Optimality.lean) | Proves `optimal_bits` for the fixed `Gauge` constraints. Import this module separately to use it. |

The [ATG subtree](FLT/ATG/) is organized by mathematical role. The original declaration namespaces, including `OAI.NumberTheory`, are retained for tracing the source proofs. These names do not refer to external packages. Theorems about Beal’s conjecture, the Riemann hypothesis and the abc conjecture are not premises of FLT.

## Origin

This version adapts [FLTspeedrun, proof-lines at 80ee2f26](https://github.com/AndrewVSutherland2/FLTspeedrun/tree/80ee2f267a0a1feeb003d9f4048b68bd951fedc9/proof-lines), derived from [OpenAI’s Lean development](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean). The height estimates, treatment of odd exponents, fifth-power cutoff and modular organization here differ from that source. The [notes](RESEARCH.md) distinguish these changes from the existing ATG input. This work used AI assistance. See [LICENSE](LICENSE) and [NOTICE](NOTICE) for the Apache 2.0 terms and attribution.
