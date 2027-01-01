# Verification record

[Reproduction commands](README.md#reproduce-on-x86-64-linux) · [Entry points](Audit.lean) · [Workflow](../.github/workflows/triangle-data.yml)

Local checks on January 1, 2027 (JST), Linux x86-64. The second run started without a project build directory and used a separate checkout of the same nine pinned dependencies and cached Mathlib objects. Both proof runs produced identical axiom reports and dependency TSVs.

| Check | Observed result |
|---|---|
| Lean | 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36` |
| Mathlib | [58f6e1ab](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf), matching [manifest](lake-manifest.json) |
| Lake | 4,601 jobs, all seven project modules built successfully |
| Statements | Expanded measurements, all six conditions, the angle-sum equivalence, the equality boundary, ambient isometry, quotient and two exact realization tests passed |
| Roots and axioms | 34 public theorems, all 34 reports checked, only `propext`, `Classical.choice` and `Quot.sound` |
| Imports | 4,051 modules, 20 named prior law or angle-sum declarations absent |
| Proof dependencies | 22,728 declarations from named roots, 22,771 after seeding with all 150 project declarations, 555,292 edges, zero violations |
| Independent replay | 34 proofs found in export, 21,831 declarations accepted by `con-leche --verified` |
| Checker | Lean 4.38.0-rc2 Linux x86-64 binary, SHA-256 `ffc7a69740a5c2c53a9a580221adf0b5cb3ce405679e312a356e42f16492a621` |

The [source check](scripts/check_sources.py) compares the theorem list against the named reports and rejects proof placeholders, new axioms and native-evaluation shortcuts. The [statement checks](Audit.lean) run under `--trust=0` with warnings treated as errors. The right triangle $(3,4,5)$ and obtuse triangle $(3,5,7)$ are exact Lean regression examples. The three negative examples about the angle sum are named theorems included in independent replay.

## Circularity checks

[DependencyAudit.lean](DependencyAudit.lean) opens the compiled project at private visibility. It checks every imported module, then walks the actual constant graph through types, bodies (including opaque ones), inductive families, constructors and recursor rules. A second pass covers declarations outside the named roots. New axioms and forbidden dependencies fail the check with a path.

The only reachable declarations from `Mathlib.Geometry.Euclidean` were:

- `EuclideanGeometry.angle`, the three-point angle.
- `InnerProductGeometry.angle`, arccos of a normalized real inner product.

All other declarations in this module tree are rejected on reachability, even if a permitted angle file defines them. The audit rejects imports of [Triangle](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Geometry/Euclidean/Triangle.lean), congruence, sphere, right-angle and other Euclidean modules outside the two definition files. Additional checks cover complex polar-coordinate versions, known aliases, and common squared-norm expansion lemmas. The elementary `Complex.normSq_add` identity occurs in building the complex metric via `Complex.norm_add_le'`. Only that incoming edge is permitted.

[check_graph.py](scripts/check_graph.py) requires 20 paths through proof bodies. For example, the realization uses `canonical_realizes`, `recover_angle` and our own coordinate polarization. The bridge from angles to inner products uses `Real.cos_arccos` and Cauchy–Schwarz. The quadratic test reaches `quad_factor` via a private helper. Congruence reaches both complex normalization and point recovery from three distances.

A negative control for the original five-way theorem deliberately called `InnerProductGeometry.cos_angle` through a private helper in a separate test module. The checker rejected the path `target → private helper → InnerProductGeometry.cos_angle`. The tested theorem is available from the permitted imports, so this exercises the proof-body guard independently of the import restrictions.

## New sixth condition

The [direct implication](TriangleData/WeakTriangle.lean) starts with the sine ratios, the symmetric equation and the three non-strict side inequalities. The proof recovers all three side equations before deriving the angle sum. Its separate dependency traversal reaches 16,818 declarations. The check rejects any dependency on `TriangleData.Data.Sum`, any project module other than Basic and WeakTriangle, and any declaration from Mathlib's Euclidean geometry modules. The two angle definitions used in the geometric part of the full result do not enter this implication.

The graph check requires paths to this proof from `full`, `sum_iff_weak`, `strict_of_sine_quad_weak` and `sine_quad_weak_iff_unique_class`. A separate negative test on a copy of the graph inserted a type edge from the private `rigidity` lemma to `TriangleData.Data.Sum`. The traversal rejected it. The statement tests also rule out equality in a side inequality under the two scalar tests.

## Independent checker and scope

[replay.py](scripts/replay.py) runs the 4.37.1 `leanexport` on all 34 theorem names and checks that each appears as a theorem with a value before replay. The verified checker runs over the exported dependency closure. Its count differs from the graph walk because the latter also tracks structural links and declarations outside the exported proofs. Unrelated Mathlib theorems are outside the replay.

The dependency check establishes non-use of the identified existing triangle laws on the pinned version. It relies on basic Mathlib analysis, including trigonometric identities, the real inner product and the complex metric. It does not classify arbitrary mathematical statements by semantic equivalence. The three standard Lean axioms listed above remain in the trusted assumptions.

The CI artifact `TriangleData-audit` retains the full graph, roots, paths, build, source, axiom and replay logs. The two local runs produced SHA-256 `eb91cee8afa59ffc40a805ece1660885b1396d4439c18e3436239d42047d9de3` for `dependencies.tsv` and `fff8a3a36a0a3a223957685fb5e3be80bd736148ba5f74234e798e41d606a2ff` for `axioms.log`. These digests document the runs and are not imposed as invariants on output ordering.
