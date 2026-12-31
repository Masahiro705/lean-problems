import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A finite quadratic bound for the mean logarithmic cost

After clearing powers of two the checker uses only integers.  The pointwise
bound becomes affine in the squared deviation after taking logarithms.  Its
nonconstant part disappears on summation by the given second moment.
-/

namespace Sigma4

open Finset

/-- The positive integer weights `W` need not describe the distribution of `f`.
Only the second moment about the centre of the range enters the estimate. -/
theorem quadratic_weight_bound {A : Type*} [Fintype A]
    (d : ℕ) (f : A → Fin (d+1))
    (hm : (∑ x, (((2 * (f x).val - d) + (d - 2 * (f x).val) : ℕ) : ℝ) ^ 2) =
      (Fintype.card A : ℝ) * d)
    (c a : ℕ) (W : Fin (d+1) → ℕ) (hw : ∀ j, 0 < W j)
    (h : ∀ j : Fin (d+1), (∑ b, W b)^256 * 2^(a*d) ≤
      W j ^ 256 * 2^(c + a * ((2*j.val - d) + (d - 2*j.val))^2)) :
    ∃ w : Fin (d+1) → ℝ, (∀ b, 0 ≤ w b) ∧ (∑ b, w b ≤ 1) ∧ (∀ x, 0 < w (f x)) ∧
      ∑ x, -Real.log (w (f x)) ≤ (Fintype.card A : ℝ) * ((c : ℝ) * Real.log 2 / 256) := by
  let N : ℕ := ∑ b, W b
  let D (j : Fin (d+1)) : ℕ := (2*j.val - d) + (d - 2*j.val)
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (sum_pos (fun j _ => hw j) univ_nonempty)
  have hW (j) : 0 < (W j : ℝ) := Nat.cast_pos.mpr (hw j)
  let w (j : Fin (d+1)) : ℝ := (W j : ℝ) / N
  have hp (j) : 0 < w j := div_pos (hW j) hN
  refine ⟨w, fun j => (hp j).le, ?_, fun x => hp (f x), ?_⟩
  · unfold w
    simp only [div_eq_mul_inv]
    rw [← sum_mul, ← Nat.cast_sum, mul_inv_cancel₀ hN.ne']
  · have point (j) :
        -Real.log (w j) ≤ (c : ℝ) * Real.log 2 / 256 +
          ((a : ℝ) * Real.log 2 / 256) * (((D j : ℝ) ^ 2) - d) := by
      have hh : (N : ℝ)^256 * 2^(a*d) ≤
          (W j : ℝ)^256 * 2^(c + a * D j^2) := by exact_mod_cast h j
      have e := Real.log_le_log (mul_pos (pow_pos hN _) (pow_pos zero_lt_two _)) hh
      rw [Real.log_mul (pow_ne_zero _ hN.ne') (pow_ne_zero _ two_ne_zero),
        Real.log_mul (pow_ne_zero _ (hW j).ne') (pow_ne_zero _ two_ne_zero)] at e
      simp only [Real.log_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_pow] at e
      rw [show w j = (W j : ℝ) / N from rfl, Real.log_div (hW j).ne' hN.ne']
      linarith only [e]
    refine (sum_le_sum (s := univ) fun x _ => point (f x)).trans ?_
    change ∑ x, (D (f x) : ℝ)^2 = (Fintype.card A : ℝ) * d at hm
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hm, sum_const, sum_const,
      card_univ, nsmul_eq_mul, nsmul_eq_mul, sub_self, mul_zero, add_zero]

end Sigma4
