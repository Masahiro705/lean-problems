# Two-generator Rubik groups (R and U)

[![RubikRU](https://github.com/Masahiro705/lean-problems/actions/workflows/rubik-ru.yml/badge.svg?branch=main)](https://github.com/Masahiro705/lean-problems/actions/workflows/rubik-ru.yml)

Hold a cube in a fixed external frame; allow only clockwise and counterclockwise rotations of its right and upper faces. On the 2×2×2, exactly two corners remain fixed. The reachable labelled oriented-corner states number **29,160**, and their group is the semidirect product (ℤ/3ℤ)⁵ ⋊ S₅ with the exceptional six-point permutation action of S₅. The exact diameters are **17** (QTM: a 180° turn costs two) and **14** (FTM: a 180° turn costs one). A certified executable solver always returns a shortest word. At the maximum distances there are respectively 18 and 22 states.

For the ordinary 3×3×3 (unmarked centers, fixed frame), R/U preserve the edge orientations; seven edges can move and five remain fixed. The generated corner–edge group is precisely the subgroup of pairs of matching permutation parity, of order **73,483,200**. The full-cube order has a structural proof, not a 73-million-state enumeration. The diameters above are only for the two-face **2×2×2** model; no 3×3×3 diameter claim.

## Lean endpoints

- [Geometry.lean](RubikRU/Geometry.lean): `geometry_position`, `geometry_sticker`, `fixed_corners`: verify rigid rotations against corner and sticker normals on all eight corners. `step_half_R`, `step_half_U` and inverse laws check move costs. `sticker_qtm_diameter`, `sticker_ftm_diameter` transfer the exact metric to physical sticker permutations.
- [PositionGroup.lean](RubikRU/PositionGroup.lean): color-preserving position permutations on the five perfect matchings of K₆; `colorGroupIso : H ≃* Equiv.Perm (Fin 5)`.
- [TwistGroup.lean](RubikRU/TwistGroup.lean): `twistIso : T ≃+ (Fin 5 → ZMod 3)` and destination-coordinate permutation action; [Generated.lean](RubikRU/Generated.lean): `canonicalIso`, `sticker_group_card`, `generated_eq_top`, injective homomorphism into actual moving sticker permutations.
- [Structural.lean](RubikRU/Structural.lean): separate `structural_generated_eq_top` proves generation with 120 short position words, a 12-turn pure twist, conjugation by lifts, and the five twist-difference generators. It does **not** depend on the 29,160-state distance labels.
- [Certificates.lean](RubikRU/Certificates.lean) and [Solver.lean](RubikRU/Solver.lean): exact shortest lengths via a checked potential, `qSolve_optimal`, `fSolve_optimal`, `qFarthestCount`, `fFarthestCount`.
- [FullCube.lean](RubikRU/FullCube.lean): `fullGenerated_eq_compatible`, `full_group_card`; edge transposition witnesses and edge-only three-cycle. [EdgeGeometry.lean](RubikRU/EdgeGeometry.lean) verifies edge coordinates and orientations, including all five fixed edges.

[Japanese derivation](PROOF-JA.md) · [Earlier work](APPENDIX.md) · [Verification](VERIFICATION.md) · [Raw paired benchmark](benchmarks/lean.csv)

## Reproduce

Lean 4.37.1 and Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.

```sh
lake exe cache get $(awk '/^import Mathlib\./ {print $2}' RubikRU/*.lean | sort -u)
lake build
lake env lean --trust=0 Audit.lean
# With the pinned independent con-leche checker first on PATH:
bash audit.sh
# Paired timings (4 generators QTM / 6 generators FTM):
lake env lean --run scripts/Bench.lean 4 5
lake env lean --run scripts/Bench.lean 6 5
```

All packed tables are generated from exact integer arithmetic; all used properties are proved in Lean, without a native computation axiom. The CI verifies source policy, independent sticker/permutation computations, pinned dependency lock, all named theorem roots and proof paths, and independent replay using the named-root NDJSON exporter.
