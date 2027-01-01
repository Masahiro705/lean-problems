# Homotopy classification of maps between finite circles

This project (LP-CAND-20270101-2) gives a uniform classification, including all odd-sized and even-sized finite spaces with crown cores. It uses Lean 4.37.1 and locked Mathlib, but no other external mathematical project.

Let C_m be the finite T₀ space with 2m vertices, numbered modulo 2m, with all even vertices below their two neighbouring odd vertices (m ≥ 2). Open sets are upper sets. These are finite models of circles; we use **actual continuous-map homotopy**, not homotopy only after geometric realization.

For a continuous map C_m → C_n, lift its closed walk to the integers: each source edge contributes −1, 0, or +1; the sum P is divisible by 2n. The winding is k=P/(2n).

- |k|n > m: no map exists.
- |k|n < m: all maps of winding k belong to exactly one homotopy class.
- |k|n = m: there are exactly n maps of winding k, each an isolated class.

Consequently, writing q=⌊m/n⌋, the number of unbased homotopy classes is 2q+1 when n does not divide m, and 2q−1+2n when it does. The same formula holds for **any** topological spaces equipped with actual homotopy equivalences to the two crowns; in particular it survives inserting or deleting beat points, regardless of original cardinality.

## Composition and the homotopy category

Write the two maps as `C_m → C_n → C_p`, first `f`, then `g`. The code
for the composite is computed by [Circle.compose](FiniteCircle/CodeComposition.lean).
The winding is always `w(g) * w(f)`.

| Inputs | Code of the composite |
|---|---|
| At least one strict, i.e. `abs(w(f)) * n < m` or `abs(w(g)) * p < n` | Strict, with winding `w(g) * w(f)` |
| Both saturated, with lifts `a + s*i` and `b + t*i` | Saturated, with seed `(b + t*a) mod (2*p)` and slope `t*s` |

Here seeds are even vertices, slopes are ±1, and the identity has seed 0 and
slope +1. A saturated map can have winding of magnitude larger than one.
`Circle.realize_comp` proves the arithmetic rule agrees with composition of
actual maps modulo ordinary homotopy. In category notation `f ≫ g` means
`g ∘ f`, written `g * f` in the endomorphism monoid.

For each `m ≥ 2`, there is a multiplicative equivalence

```lean
Circle.endEquiv (A : Circle) :
    TopClasses A.space A.space ≃* WithZero (DihedralGroup A.m)
```

The group has order `2*m`. Its rotation `r i` acts by `x ↦ x + 2*i` and its
reflection `sr i` by `x ↦ -x - 2*i` on vertices. This also works at `m = 2`,
where the group is the Klein four group. The added zero is the constant class.
A choice of crown comparison per space gives the same description for
nonminimal models, including those with an odd number of points.

| File | Main results |
|---|---|
| [Composition](FiniteCircle/Composition.lean) | `winding_comp`, `saturated_comp` on arbitrary composable crown maps |
| [HomotopyCategory](FiniteCircle/HomotopyCategory.lean) | `topCore_comp`, `topCoreEnd`, category of spaces with a chosen crown comparison |
| [CodeComposition](FiniteCircle/CodeComposition.lean) | `Circle.compose`, `Circle.realize_comp`, `CircleModel.encode_comp`, category of codes |
| [Equivalence](FiniteCircle/Equivalence.lean) | `CircleModel.classification_equivalence`, `CircleModel.windingNumber_comp` |
| [Dihedral](FiniteCircle/Dihedral.lean) | `Circle.endEquiv`, `Circle.zero_iff_constant`, `modelEndEquiv`, `modelEnd_spec` |

## Classification and counting

| File | Theorem or definition |
|---|---|
| [Topology](FiniteCircle/Topology.lean) | `fence_iff_homotopic`: pointwise comparison fences coincide with ordinary homotopy for a finite source and upper-set spaces |
| [Endpoints](FiniteCircle/Endpoints.lean) | `topological_classification`: complete criterion for two maps; saturated classes are singletons |
| [Representatives](FiniteCircle/Representatives.lean) | `exists_increment`: all and only allowed increments are realized |
| [Count](FiniteCircle/Count.lean) | `classCodes`: explicit bijection of classes with strict integer degrees and saturated sign/seed pairs |
| [Cardinality](FiniteCircle/Cardinality.lean) | `class_count_closed`: exact count |
| [General](FiniteCircle/General.lean) | `general_count`, `five_to_four`, `seven_to_four`; arbitrary beat-point deletions in [Fence](FiniteCircle/Fence.lean) |
| [Spaces](FiniteCircle/Spaces.lean) | `finite_space_count` for arbitrary finite T₀ topology via specialization; `any_space_count` even without T₀ or finiteness when actual crown homotopy equivalences are given |
| [Insert](FiniteCircle/Insert.lean) | `crown_no_up_beat`, `crown_no_down_beat`; edge insertion and explicit five-point circle |
| [Examples](FiniteCircle/Examples.lean) | 4→4: five classes; 6→4: three; 8→4: seven. Equal winding with and without spare steps |

[Japanese proof notes](PROOF-JA.md) · [Prior work and scope](APPENDIX.md) · [Verification](VERIFICATION.md)

## Build and independent check

Install Lean from `lean-toolchain`, use the pinned Mathlib lock, and extract the independent checker as specified in [.github/workflows/finite-circle.yml](../.github/workflows/finite-circle.yml). Put it on PATH before the Lean toolchain's bundled checker.

```sh
lake exe cache get $(awk '/^import Mathlib\./ {print $2}' FiniteCircle/*.lean | sort -u)
bash audit.sh
```

No finite enumeration, floating-point calculation or native evaluation is used in the theorem proofs. The separate Python regression enumerates small cases only.
