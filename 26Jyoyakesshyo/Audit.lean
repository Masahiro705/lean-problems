import Jyoya

/-!
Restate the six targets at the public interface. In particular the geometric
target uses the ordinary Mathlib angle in an arbitrary Euclidean plane.
-/

open Polynomial Affine EuclideanGeometry

example (m : ℕ) (hm : 0 < m) :
    (∃ d : ℕ, d ∣ m ^ 2 ∧ m < d ∧ (d : ℝ) ≤ m + Real.sqrt m + 1) ↔
    ∃ t : ℕ, 0 < t ∧ m = t * (t + 1) :=
  Jyoya.Problem1.solution m hm

example (m : ℤ) (hm : 0 < m) :
    (∃ d : ℤ, 0 < d ∧ d ∣ m^2 ∧ m < d ∧ (d : ℝ) ≤ (m : ℝ) + Real.sqrt m + 1) ↔
    ∃ t : ℤ, 0 < t ∧ m = t * (t + 1) :=
  Jyoya.Problem1.solution_integer m hm

example {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    IsLeast {m | ∃ T, Jyoya.Problem2.Plays (Jyoya.Problem2.initial n k) m T ∧
      ∀ i j, T i ⊆ T j ∨ T j ⊆ T i} (n - n.gcd k) :=
  Jyoya.Problem2.solution hk hkn

section
open Jyoya.Problem2.Audit

example {k n : ℤ} (hk : 1 ≤ k) (hn : k < n) :
    IsLeast {m : ℤ | ∃ t ∈ attainable n.toNat k.toNat, (t : ℤ) = m} (n - Int.gcd n k) :=
  minimum_int hk hn

example {n : ℕ} (A B : Position n) :
    Step A B ↔ ∃ i j, i ≠ j ∧ B i = A i ∩ A j ∧ B j = A i ∪ A j ∧
      ∀ a, a ≠ i → a ≠ j → B a = A a := Iff.rfl
end

section
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]

open Jyoya.Problem3.Audit
open scoped RealInnerProductSpace

-- Fix the literal construction independently of its normalization to Mathlib objects.
example (T : Triangle ℝ P) (d : Drawing P) :
    Given T d ↔
    (d.inc.center ∈ T.interior ∧ ∀ i, d.inc.IsTangent
      (affineSpan ℝ (Set.range (T.faceOpposite i).points))) ∧
    (∀ i, T.points i ∈ d.circ) ∧ d.I = d.inc.center ∧
    (d.D ∈ d.inc ∧ Wbtw ℝ (T.points 1) d.D (T.points 2)) ∧
    (d.X ∈ d.circ ∧ d.X ∈ line[ℝ,T.points 0,d.D] ∧ d.X ≠ T.points 0) ∧
    (d.M ∈ d.circ ∧ d.M ∈ line[ℝ,T.points 0,d.I] ∧ d.M ≠ T.points 0) ∧
    (d.Y ∈ line[ℝ,d.M,d.X] ∧ d.Y ∈ line[ℝ,T.points 1,T.points 2]) ∧
    (d.H ∈ line[ℝ,d.I,d.Y] ∧ ⟪T.points 0 -ᵥ d.H, d.Y -ᵥ d.I⟫ = 0) := Iff.rfl

-- Uniqueness concerns the construction alone. Unfold Result at the point of use.
example (A B C : P) (hn : ¬ Collinear ℝ ({A,B,C} : Set P)) (hlt : dist A B < dist A C) :
    let T : Triangle ℝ P := ⟨![A,B,C], affineIndependent_iff_not_collinear_set.mpr hn⟩
    (∃! d, Given T d) ∧ ∀ d, Given T d →
      Sbtw ℝ B d.D C ∧ Sbtw ℝ d.Y B C ∧ ¬ Wbtw ℝ B d.Y C ∧
      A ≠ d.D ∧ A ≠ d.I ∧ d.I ≠ d.D ∧ d.X ≠ d.M ∧ d.I ≠ d.Y ∧
      A ≠ d.H ∧ d.H ≠ d.D ∧
      Real.pi / 2 < ∠ A d.H d.D ∧ ∠ A d.H d.D < Real.pi ∧ ∠ A d.H d.D = ∠ A d.I d.D :=
  Jyoya.Problem3.full A B C hn hlt

-- Compatibility for callers with a pre-existing configuration.

example (T : Triangle ℝ P) {X M Y H : P}
    (hlt : dist (T.points 0) (T.points 1) < dist (T.points 0) (T.points 2))
    (hx : X ∈ T.circumsphere) (hx' : X ∈ line[ℝ, T.points 0, T.touchpoint ∅ 0])
    (hx0 : X ≠ T.points 0)
    (hm : M ∈ T.circumsphere) (hm' : M ∈ line[ℝ, T.points 0, T.incenter])
    (hm0 : M ≠ T.points 0)
    (hy : Y ∈ line[ℝ, M, X]) (hy' : Y ∈ line[ℝ, T.points 1, T.points 2])
    (hh : (orthogonalProjection line[ℝ, T.incenter, Y] (T.points 0) : P) = H) :
    ∠ (T.points 0) H (T.touchpoint ∅ 0) =
      ∠ (T.points 0) T.incenter (T.touchpoint ∅ 0) :=
  Jyoya.Problem3.solution T hlt hx hx' hx0 hm hm' hm0 hy hy' hh
end

example (f : ℝ → ℝ) (hf : ∀ x, 0 < x → 0 < f x) :
    (∀ x y : ℝ, 0 < x → 0 < y →
      f (f x + y / x) + f (f x + 1 / (x * y)) = f (f (x * y)) / y) ↔
    ∀ x, 0 < x → f x = 1 / x :=
  Jyoya.Problem4.solution_real f hf

example (f : {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :
    (∀ x y, f (f x + y / x) + f (f x + 1 / (x * y)) = f (f (x * y)) / y) ↔
    ∀ x, f x = 1 / x :=
  Jyoya.Problem4.solution f

example : ∃! f : {x : ℝ // 0 < x} → {x : ℝ // 0 < x}, Jyoya.Problem4.RealEquation f :=
  Jyoya.Problem4.unique_solution

example (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (∃ k : ℕ, 0 < k ∧ ((9 : ℚ)^p - 1) / ((p : ℚ)^2 - 32 * (q : ℚ)^2) = k) ↔
      p = 17 ∧ q = 3 :=
  Jyoya.Problem5.solution p q hp hq

example (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (0 < (p : ℤ)^2 - 32 * (q : ℤ)^2 ∧
      (p : ℤ)^2 - 32 * (q : ℤ)^2 ∣ (9 : ℤ)^p - 1) ↔ p = 17 ∧ q = 3 :=
  Jyoya.Problem5.solution_integer p q hp hq

example (n : ℕ) (hn : 0 < n) :
    ∃ P : Finset ℂ[X], (∀ p, p ∈ P ↔
      p.degree = (n : WithBot ℕ) ∧ p.comp (X ^ 2 - 2) = p * p.comp (-X)) ∧
      P.card = 2 ^ n ∧ ∑ p ∈ P, (p.roots.map fun a => a ^ 2).sum =
      (4 * (n : ℂ) + 1) * 2 ^ (n - 1) :=
  Jyoya.Problem6.solution n hn

section
open Jyoya.Audit6
open scoped Classical

example (n : ℕ) (p : ℂ[X]) :
    Statement n p ↔ p.coeff n ≠ 0 ∧ (∀ m, n < m → p.coeff m = 0) ∧
      ∀ x : ℂ, p.eval (x ^ 2 - 2) = p.eval x * p.eval (-x) := Iff.rfl

example {n : ℕ} (p : ℂ[X]) (a : Fin n → ℂ) :
    Lists p a ↔ ∀ (z : ℂ) (k : ℕ), (X - C z) ^ k ∣ p ↔
      k ≤ (Finset.univ.filter fun i => z = a i).card := Iff.rfl

example (n : ℕ) (hn : 0 < n) :
    letI : Finite (Family n) := family_finite hn
    letI := Fintype.ofFinite (Family n)
    Fintype.card (Family n) = 2 ^ n ∧
    (∃ a : Family n → Fin n → ℂ, ∀ p, Lists p.val (a p)) ∧
    ∀ a : Family n → Fin n → ℂ, (∀ p, Lists p.val (a p)) →
      ∑ p : Family n, ∑ i : Fin n, (a p i) ^ 2 = (4 * (n : ℂ) + 1) * 2 ^ (n - 1) :=
  Jyoya.Audit6.audit n hn
end

-- First the six final statements, then every other public theorem.
#print axioms Jyoya.Problem1.solution
#print axioms Jyoya.Problem2.solution
#print axioms Jyoya.Problem3.full
#print axioms Jyoya.Problem4.solution
#print axioms Jyoya.Problem5.solution
#print axioms Jyoya.Problem6.solution

#print axioms Jyoya.Audit6.audit
#print axioms Jyoya.Audit6.by_evaluation
#print axioms Jyoya.Audit6.distinct_total
#print axioms Jyoya.Audit6.family_finite
#print axioms Jyoya.Audit6.lists_iff
#print axioms Jyoya.Audit6.lists_zeros
#print axioms Jyoya.Audit6.nonzero
#print axioms Jyoya.Audit6.repeated
#print axioms Jyoya.Audit6.roots_exist
#print axioms Jyoya.Audit6.statement_iff
#print axioms Jyoya.Problem1.divisor_iff
#print axioms Jyoya.Problem1.solution_integer
#print axioms Jyoya.Problem1.upper_iff
#print axioms Jyoya.Problem2.Audit.attainable_eq
#print axioms Jyoya.Problem2.Audit.decode_bijective
#print axioms Jyoya.Problem2.Audit.goal_iff
#print axioms Jyoya.Problem2.Audit.iterate_index
#print axioms Jyoya.Problem2.Audit.minimum
#print axioms Jyoya.Problem2.Audit.minimum_int
#print axioms Jyoya.Problem2.Audit.next_index
#print axioms Jyoya.Problem2.Audit.row_bijective
#print axioms Jyoya.Problem2.Audit.start_eq
#print axioms Jyoya.Problem2.Audit.step_iff
#print axioms Jyoya.Problem2.Audit.trace_iff
#print axioms Jyoya.Problem2.Audit.trace_succ
#print axioms Jyoya.Problem2.Audit.trace_zero
#print axioms Jyoya.Problem2.Audit.update_exactly
#print axioms Jyoya.Problem2.lowerBound
#print axioms Jyoya.Problem2.upperBound
#print axioms Jyoya.Problem3.Audit.all_drawings
#print axioms Jyoya.Problem3.Audit.base_iff
#print axioms Jyoya.Problem3.Audit.circle_iff
#print axioms Jyoya.Problem3.Audit.circumcircle_iff
#print axioms Jyoya.Problem3.Audit.conclusion
#print axioms Jyoya.Problem3.Audit.construction
#print axioms Jyoya.Problem3.Audit.contact
#print axioms Jyoya.Problem3.Audit.drawing_unique
#print axioms Jyoya.Problem3.Audit.example_plane
#print axioms Jyoya.Problem3.Audit.foot_iff
#print axioms Jyoya.Problem3.Audit.foot_unique
#print axioms Jyoya.Problem3.Audit.full
#print axioms Jyoya.Problem3.Audit.incenter_iff
#print axioms Jyoya.Problem3.Audit.incenter_segments_iff
#print axioms Jyoya.Problem3.Audit.incircle_iff
#print axioms Jyoya.Problem3.Audit.incircle_touches_segments
#print axioms Jyoya.Problem3.Audit.line_iff
#print axioms Jyoya.Problem3.Audit.no_segment_intersection
#print axioms Jyoya.Problem3.Audit.normalize
#print axioms Jyoya.Problem3.Audit.obtuse
#print axioms Jyoya.Problem3.Audit.radii_pos
#print axioms Jyoya.Problem3.Audit.sideLine_eq
#print axioms Jyoya.Problem3.Audit.side_distance
#print axioms Jyoya.Problem3.Audit.unique_circumcircle
#print axioms Jyoya.Problem3.Audit.unique_incenter
#print axioms Jyoya.Problem3.Audit.unique_incenter_segments
#print axioms Jyoya.Problem3.Audit.unique_incircle
#print axioms Jyoya.Problem3.Audit.xy_onto
#print axioms Jyoya.Problem3.coordinate_construction
#print axioms Jyoya.Problem3.coordinate_data
#print axioms Jyoya.Problem3.coordinate_extension
#print axioms Jyoya.Problem3.coordinate_solution
#print axioms Jyoya.Problem3.coordinate_strict
#print axioms Jyoya.Problem3.frame_exists
#print axioms Jyoya.Problem3.inner_cos
#print axioms Jyoya.Problem3.length_sq
#print axioms Jyoya.Problem3.solution
#print axioms Jyoya.Problem3.xy_angle
#print axioms Jyoya.Problem3.xy_circle
#print axioms Jyoya.Problem3.xy_dist
#print axioms Jyoya.Problem3.xy_injective
#print axioms Jyoya.Problem3.xy_inner
#print axioms Jyoya.Problem3.xy_line
#print axioms Jyoya.Problem3.xy_origin
#print axioms Jyoya.Problem4.equation_iff
#print axioms Jyoya.Problem4.solution_exact
#print axioms Jyoya.Problem4.solution_real
#print axioms Jyoya.Problem4.solution_values
#print axioms Jyoya.Problem4.unique_solution
#print axioms Jyoya.Problem5.denominator_ne_zero
#print axioms Jyoya.Problem5.positive_dvd_iff
#print axioms Jyoya.Problem5.quotient_iff
#print axioms Jyoya.Problem5.solution_integer
#print axioms Jyoya.Problem6.S_eq_sum
#print axioms Jyoya.Problem6.count_invariants
#print axioms Jyoya.Problem6.fixed
#print axioms Jyoya.Problem6.polyEquiv_val
