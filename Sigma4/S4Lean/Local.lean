module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
# Local diagonal comparison for conditional weights

We work with the exponential of the local ATG functional at two points
a unit distance apart. Direct sums become sums and tensor products become
products. A restriction to a subset of diagonal coordinates only decreases
the value. We prove these facts here in the finite form used below.
-/
namespace Sigma4.ATG
open Finset Real
variable {A B U : Type*} [Fintype A] [Fintype B] [Fintype U]

/-- Exponentiated local value on a diagonal array, in log coordinates.
For entries 2^(k i), place 2 and scale 1/(N log 2), take t i = -k i / N.
Allowing real coordinates avoids constructing a common denominator. -/
noncomputable def mass (t : A → ℝ) : ℝ := ∑ i, exp (t i)

/-- Coordinate projections at both ends give an integral restriction. -/
theorem restrict (f : A → B) (t : B → ℝ) (inj : Function.Injective f) :
    mass (t ∘ f) ≤ mass t := by
  classical
  simp only [mass, Function.comp_apply]
  rw [← sum_image (f := fun y => exp (t y)) inj.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (exp_pos _).le

/-- The value of a direct sum of diagonal tensor products. Only the
factors within a fixed block are multiplied. -/
theorem blocks {Y : U → Type*} [∀ q, Fintype (Y q)] [DecidableEq U]
    (g : B → ∀ q, Y q → ℝ) :
    mass (fun y : B × (∀ q, Y q) => ∑ q, g y.1 q (y.2 q)) =
      ∑ z, ∏ q, mass (g z q) := by
  simp [mass, Fintype.sum_prod_type, exp_sum, Fintype.prod_sum]

/-- Restrict a diagonal tensor along an injection. The tangent inequality
turns a nonnegative total log weight into a lower bound on its mass. -/
theorem diagonal (f : A → B) (g : B → ℝ) (inj : Function.Injective f)
    (mean : 0 ≤ ∑ x, g (f x)) :
    (Fintype.card A : ℝ) ≤ mass g := by
  calc
    (Fintype.card A : ℝ) ≤ ∑ x, (g (f x) + 1) := by
      simpa [sum_add_distrib] using mean
    _ ≤ mass (g ∘ f) := sum_le_sum fun x _ => add_one_le_exp _
    _ ≤ mass g := restrict f g inj

/-- A direct sum over B of tensor products over U. Every row can
depend on all of the shared coordinates in B. -/
theorem conditional {Y : U → Type*} [∀ q, Fintype (Y q)]
    (b : A → B) (X : A → ∀ q, Y q) (g : B → ∀ q, Y q → ℝ) (M : U → ℝ)
    (hM : ∀ q, 0 ≤ M q)
    (inj : Function.Injective (fun x => (b x, X x)))
    (mean : ∀ q, 0 ≤ ∑ x, g (b x) q (X x q))
    (row : ∀ q z, (∑ j, exp (g z q j))^2 ≤ M q) :
    (Fintype.card A : ℝ)^2 ≤ (Fintype.card B : ℝ)^2 * ∏ q, M q := by
  classical
  have bound := diagonal _ (fun y : B × (∀ q, Y q) => ∑ q, g y.1 q (y.2 q)) inj
    (by rw [sum_comm]; exact sum_nonneg fun q _ => mean q)
  have hs : (Fintype.card A : ℝ) ≤ Fintype.card B * √(∏ q, M q) := by
    refine bound.trans ?_
    rw [blocks, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine sum_le_sum fun z _ => ?_
    apply le_sqrt_of_sq_le
    rw [← prod_pow]
    exact prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun q _ => row q z)
  have hn : 0 ≤ ∏ q, M q := prod_nonneg fun q _ => hM q
  simpa only [mul_pow, sq_sqrt hn] using pow_le_pow_left₀ (by positivity) hs 2

/-- Pay only for prediction errors. No independence of the coordinates
or conditional moment bound is required. -/
theorem quadratic (d : U → ℕ) (Q : U → ℝ) (h : ∀ q, 3 ≤ Q q)
    (b : A → B) (X : A → ∀ q, Fin (d q + 1)) (predict : B → U → ℝ)
    (inj : Function.Injective (fun x => (b x, X x)))
    (moment : ∀ q, ∑ x, (2 * ((X x q).val:ℝ) - d q - predict (b x) q)^2 ≤ Fintype.card A * Q q)
    (row : ∀ q, ∀ a : ℝ, exp 1 * (∑ i : Fin (d q+1),
      exp (-((2 * (i.val:ℝ) - d q - a)^2 / (2*Q q))))^2 ≤ 427 / 100 * Q q) :
    (Fintype.card A : ℝ)^2 ≤ (Fintype.card B : ℝ)^2 * ∏ q, (427 / 100 * Q q) := by
  let g := fun z q (i : Fin (d q + 1)) =>
    1 / 2 - (2 * (i.val:ℝ) - d q - predict z q)^2 / (2*Q q)
  apply conditional b X g _ _ inj
  · intro q
    have hq := h q
    simp only [g, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div]
    rw [sub_nonneg, div_le_iff₀ (by linarith : 0 < 2 * Q q)]
    exact (moment q).trans (le_of_eq (by ring))
  · intro q z
    simp only [g, sub_eq_add_neg, exp_add, ← mul_sum, mul_pow, ← exp_nat_mul]
    norm_num
    simpa [sub_eq_add_neg] using row q (predict z q)
  · intro q
    have hq := h q
    positivity

end Sigma4.ATG
