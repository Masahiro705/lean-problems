# Verification record

[Project](README.md) · [Proof notes](RESEARCH.md) · [Source correspondence](SOURCES.tsv)

## Continuous verification

The [FLT workflow](../.github/workflows/flt.yml) starts from a fresh checkout, fetches the Mathlib cache and checks each package revision against `lake-manifest.json`. It uses no local package overrides or restored FLT build products. The [run logs](https://github.com/Masahiro705/lean-problems/actions/workflows/flt.yml) show four required steps in the same workspace.

1. `lake build` builds the main proof and `FLT.Optimality`.
2. `bash audit.sh --only axioms` checks the statements and nine axiom reports.
3. `bash audit.sh --only dependencies` checks proof reachability and source coverage.
4. `bash audit.sh --only replay` runs the independent checker on both roots in verified mode.

Use `bash audit.sh --replay` to run the same sequence locally. The `--only` commands expect the build from step 1.

## Local checks on 30 December 2026 (JST)

| Check | Observed result |
|---|---|
| Main theorem alone, `lake build +FLT` | Passed |
| Default library build, `lake build` | Passed, including `FLT.Optimality` |
| Statement | `fermatLastTheorem : FermatLastTheorem`, also applied to explicit positive natural bases |
| Axiom audit | All nine declarations in [Audit.lean](Audit.lean) report exactly `propext`, `Classical.choice`, `Quot.sound` |
| Local proof dependencies | 18,012 reachable declarations in 365 modules, including all 352 in `FLT.ATG` |
| Source coverage | Every proof module except the separately checked `FLT.Optimality` occurs in the main proof |
| Independent replay | `con-leche` accepted 113,496 declarations in verified mode, starting from both named roots |

The root [FLT.lean](FLT.lean) applies the reduction to the proof of `NoCrossing`. The separate result [optimal_bits](FLT/Optimality.lean) proves three minima within the `Gauge` constraints. The import closure of `FLT` excludes that module.

## Reproduce from the repository root

```sh
cd FLT
lake exe cache get
bash audit.sh --replay
```

Running `bash audit.sh` without the option skips only the last replay. The script builds the project, elaborates the statement checks, checks each axiom report and runs [Reachability.lean](scripts/Reachability.lean). The script uses Bash and standard command-line tools. Neither the audit script nor its Lean inspection program is imported into the proof. To print the count for each module, run the following in this directory after building.

```sh
lake env lean --run scripts/Reachability.lean
```

The dependency check loads private proof bodies, walks references in types and values from `fermatLastTheorem`, and counts a module only when a declaration from that module is visited. It stops at the project boundary. It rejects reachable local axioms, imported local modules with zero visits and unexpected inclusion of the optimality argument. The shell script compares the list with the proof sources on disk to catch unimported files too. This is a module-level test. A simplification lemma may still be useful to elaborate a source even when it disappears from the resulting term.

The replay uses the checker shipped with the pinned toolchain, with `--verified --olean` and two `--constant` arguments for `fermatLastTheorem` and `OAI.NumberTheory.Beal.Cyclic.Fiber.optimal_bits`. Unlike the local statistics, the replay includes transitive declarations outside this project. Its count refers to the dependencies of these roots, not the entire contents of Mathlib.

## Build inputs

[Lean](lean-toolchain) and [Mathlib](lakefile.toml) are pinned to v4.38.0-rc2. The Mathlib revision is [3b556f81](https://github.com/leanprover-community/mathlib4/commit/3b556f815b813d7d43e156c4ffc2c07abb413ce0). Mathlib is the only direct Lake dependency. Its eight inherited packages are recorded in [lake-manifest.json](lake-manifest.json). All ATG proof sources are included.

For the local run on 30 December 2026, Lake used a local `--packages` override pointing to extracted sources. The archive commit IDs of all nine packages matched the lockfile. This exercised compilation of the local proof sources against those versions. Fetching packages via a fresh Git clone was not tested in that local run. The workflow above checks a clean installation separately. The override and the build products are outside the published project.

The build sets `autoImplicit = false` and `meta.restrict = true`. The ATG code passes local instances explicitly between construction steps, so the project disables the `concreteInstances` and `style.haveILetI` linters. The axiom reports and replay are separate checks. No `sorry`, `admit`, `native_decide` or new axiom is used in the proof sources.
