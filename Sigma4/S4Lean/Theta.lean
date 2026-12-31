module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section

open Real

namespace Sigma4.ATG

private def gauss (a : ℝ) (n : ℤ) : ℝ := exp (-a * (n : ℝ)^2)

private lemma geom (a : ℝ) (ha : 14 ≤ a) (n : ℕ) :
    gauss a n ≤ (1 / 1000000 : ℝ) ^ n := by
  have he : 1000000 ≤ exp 14 := by
    calc
      (1000000 : ℝ) ≤ (2.7 : ℝ)^14 := by norm_num
      _ ≤ exp 1 ^ 14 := by gcongr; linarith [exp_one_gt_d9]
      _ = exp 14 := by rw [← exp_nat_mul]; norm_num
  calc
    gauss a n ≤ exp ((n : ℝ) * (-14)) := by
      unfold gauss
      rw [exp_le_exp, Int.cast_natCast]
      have hsq : (n : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (n : ℝ))]
    _ ≤ _ := by rw [exp_nat_mul, exp_neg, one_div]; gcongr

private lemma gsummable (a : ℝ) (ha : 14 ≤ a) :
    Summable (gauss a) := by
  have h : Summable (fun n : ℕ => gauss a n) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 1000000)
      (by norm_num)).of_nonneg_of_le (fun _ => (exp_pos _).le) (geom a ha)
  exact Summable.of_nat_of_neg h (by simpa [gauss] using h)

private lemma gbound (a : ℝ) (ha : 14 ≤ a) :
    (∑' n : ℤ, gauss a n) ≤ 1000001 / 999999 := by
  have hs := gsummable a ha
  have ht := tsum_nat_add_neg hs
  simp only [gauss, Int.cast_neg, neg_sq, Int.cast_zero, zero_pow, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero, exp_zero, ← two_mul, tsum_mul_left] at ht
  have hm := ((summable_int_iff_summable_nat_and_neg.mp hs).1).tsum_le_tsum
    (geom a ha) (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/1000000) (by norm_num))
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hm
  unfold gauss at *
  linarith

/-- Poisson summation in a normalization adapted to the parity lattice. -/
private lemma transform (Q : ℝ) (hQ : 0 < Q) :
    (∑' n : ℤ, exp (-2 * (n:ℝ)^2 / Q)) =
    √(π*Q/2) * ∑' n : ℤ, gauss (π^2*Q/2) n := by
  have hp := pi_pos
  have t := Real.tsum_exp_neg_mul_int_sq (a := 2/(π*Q)) (by positivity)
  rw [← sqrt_eq_rpow, one_div, ← sqrt_inv, inv_div] at t
  rw [show -π / (2 / (π*Q)) = -(π^2*Q/2) by field_simp] at t
  refine Eq.trans (tsum_congr fun n => ?_) t
  congr 1
  field_simp

private lemma big (Q : ℝ) (h : 3 ≤ Q) : 14 ≤ π^2*Q/2 := by
  have hπ := pi_gt_d2
  calc
    (14:ℝ) ≤ 3.14^2*3/2 := by norm_num
    _ ≤ _ := by gcongr

/-- The central Gaussian sum, including the cost of its second moment. -/
theorem theta_bound (Q : ℝ) (h : 3 ≤ Q) :
    (Real.exp 1) * (∑' n : ℤ, Real.exp (-2 * (n:ℝ)^2 / Q)) ^ 2 ≤ (427 / 100 : ℝ) * Q := by
  have hQ : 0 < Q := by linarith
  rw [transform Q hQ, mul_pow, sq_sqrt (by positivity)]
  calc
    _ ≤ 2.7182818286 * (3.141593*Q/2 * (1000001/999999:ℝ)^2) := by
      have hs : 0 ≤ ∑' n : ℤ, gauss (π^2*Q/2) n := tsum_nonneg fun _ => (exp_pos _).le
      gcongr
      · exact exp_one_lt_d9.le
      · exact pi_lt_d6.le
      · exact gbound _ (big Q h)
    _ ≤ _ := by linarith

end Sigma4.ATG
