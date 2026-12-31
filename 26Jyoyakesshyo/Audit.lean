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

example {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    IsLeast {m | ∃ T, Jyoya.Problem2.Plays (Jyoya.Problem2.initial n k) m T ∧
      ∀ i j, T i ⊆ T j ∨ T j ⊆ T i} (n - n.gcd k) :=
  Jyoya.Problem2.solution hk hkn

section
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]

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

example (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (∃ k : ℕ, 0 < k ∧ ((9 : ℚ)^p - 1) / ((p : ℚ)^2 - 32 * (q : ℚ)^2) = k) ↔
      p = 17 ∧ q = 3 :=
  Jyoya.Problem5.solution p q hp hq

example (n : ℕ) (hn : 0 < n) :
    ∃ P : Finset ℂ[X], (∀ p, p ∈ P ↔
      p.degree = (n : WithBot ℕ) ∧ p.comp (X ^ 2 - 2) = p * p.comp (-X)) ∧
      P.card = 2 ^ n ∧ ∑ p ∈ P, (p.roots.map fun a => a ^ 2).sum =
      (4 * (n : ℂ) + 1) * 2 ^ (n - 1) :=
  Jyoya.Problem6.solution n hn

#print axioms Jyoya.Problem1.solution
#print axioms Jyoya.Problem2.solution
#print axioms Jyoya.Problem3.solution
#print axioms Jyoya.Problem4.solution
#print axioms Jyoya.Problem5.solution
#print axioms Jyoya.Problem6.solution
