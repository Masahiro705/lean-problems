module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace Sigma4.ATG
open Real

private lemma gaussian_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => exp (-π * t * (n:ℝ)^2)) := by
  simpa only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero, mul_assoc] using
    summable_pow_mul_jacobiTheta₂_term_bound 0 ht 0

private lemma translated_summable {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Summable (fun n : ℤ => exp (-π / t * ((n:ℝ) - x)^2)) := by
  refine ((gaussian_summable (show 0 < 1 / (2*t) by positivity)).mul_left
    (exp (π / t * x^2))).of_nonneg_of_le (fun _ => (exp_pos _).le) ?_
  intro n
  rw [← exp_add, exp_le_exp]
  have hp := pi_pos
  field_simp
  nlinarith [sq_nonneg ((n:ℝ) - 2*x)]

/-- On the dual lattice a shift is a phase. Dropping that phase in the
triangle inequality shows that every translate has mass at most the
centered mass. The square root factor in Poisson summation cancels. -/
theorem translated_le {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∑' n : ℤ, exp (-π / t * ((n:ℝ) - x)^2)) ≤
    ∑' n : ℤ, exp (-π / t * (n:ℝ)^2) := by
  open Complex in
    let f (n : ℤ) := Complex.exp (-π * (t:ℂ) * (n:ℂ)^2 + 2 * π * (I*x) * n)
    let c := 1 / (t:ℂ) ^ (1 / 2 : ℂ)
    have hc : 0 < ‖c‖ := norm_pos_iff.mpr (one_div_ne_zero
      (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr ht.ne'))))
    have hu : 0 < (t:ℂ).re := ht
    have hm (n : ℤ) : ‖f n‖ = Real.exp (-π * t * (n:ℝ)^2) := by
      rw [show f n = Complex.exp (↑(-π * t * (n:ℝ)^2) +
        ↑(2 * π * x * (n:ℝ)) * I) by unfold f; congr 1; push_cast; ring]
      rw [norm_exp, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
    have h₁ : (∑' n, f n) = c * (↑(∑' n : ℤ, Real.exp (-π / t * ((n:ℝ) - x)^2)) : ℂ) := by
      have h := Complex.tsum_exp_neg_quadratic hu (I*x)
      rw [show I * (I * x) = -(x:ℂ) by rw [← mul_assoc, I_mul_I, neg_one_mul]] at h
      simpa only [f, c, ofReal_tsum, ofReal_exp, ofReal_mul, ofReal_neg, ofReal_pow,
        ofReal_intCast, ofReal_div, ofReal_add, sub_eq_add_neg] using h
    have h₂ : (↑(∑' n : ℤ, Real.exp (-π * t * (n:ℝ)^2)) : ℂ) =
        c * ↑(∑' n : ℤ, Real.exp (-π / t * (n:ℝ)^2)) := by
      simpa only [c, ofReal_tsum, ofReal_exp, ofReal_mul, ofReal_neg, ofReal_pow,
        ofReal_intCast, ofReal_div] using Complex.tsum_exp_neg_mul_int_sq hu
    have bound := norm_tsum_le_tsum_norm (f := f) (by simp_rw [hm]; exact gaussian_summable ht)
    simp_rw [hm] at bound
    have norm_sum (g : ℤ → ℝ) :
        ‖(↑(∑' n, Real.exp (g n)) : ℂ)‖ = ∑' n, Real.exp (g n) :=
      Complex.norm_of_nonneg (tsum_nonneg (fun _ => (Real.exp_pos _).le))
    have h₂' := congrArg norm h₂
    rw [norm_mul, norm_sum, norm_sum] at h₂'
    rw [h₁, norm_mul, norm_sum, h₂'] at bound
    exact le_of_mul_le_mul_left bound hc

/-- A finite parity lattice with arbitrary real center preserves the same mass bound. -/
theorem theta_shift (Q : ℝ) (h : 3 ≤ Q) (d : ℕ) (a : ℝ) :
    (∑ i : Fin (d+1), Real.exp (-((2 * (i.val:ℝ) - d - a)^2 / (2*Q)))) ≤
      ∑' n : ℤ, Real.exp (-2 * (n:ℝ)^2 / Q) := by
  have hQ : 0 < Q := by linarith
  have hp := pi_pos
  let x := ((d:ℝ) + a) / 2
  have ht : 0 < π * Q / 2 := by positivity
  refine le_trans ?_ ((translated_le ht x).trans (le_of_eq (tsum_congr fun n => ?_)))
  · refine hasSum_le_inj (fun i : Fin (d+1) => (i.val : ℤ))
      (by intro i j hij; exact Fin.ext (Int.ofNat_inj.mp hij)) (fun _ _ => (exp_pos _).le)
      (fun i => ?_) (hasSum_fintype _) (translated_summable ht x).hasSum
    rw [Int.cast_natCast]
    apply le_of_eq
    congr 1
    unfold x
    field_simp
    ring
  · congr 1
    field_simp

end Sigma4.ATG
