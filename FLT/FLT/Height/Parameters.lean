module
public import FLT.Cyclic.FiberGlobal
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Three choices of depth, slope and loss at two for Fermat's equation. -/
noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic.Fiber
open Real Shape
public lemma gauge_gain {a d r : ℝ} (ha : 0 ≤ a)
    (hsq : a^2 ≤ 2 * (d * (2-d))) (hr : r ≤ (1+0.840896)*a - 2) :
    2 * r ≤ unitGain d true + unitGain d false := by
  have he : 0.840896 ≤ exp (-(log 2 / 2) / 2) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (exp_pos _).le (by decide : 4 ≠ 0)).mp
    rw [← exp_natCast_mul, show ((4:ℕ):ℝ) * (-(log 2/2)/2) = -log 2 by push_cast; ring,
        exp_neg, exp_log (by norm_num)]
    norm_num
  have h := le_sqrt_of_sq_le hsq
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at h
  have hp := mul_le_mul he h ha (exp_pos _).le
  simp only [unitGain, score, weightLog, q, ite_true, Bool.false_eq_true, ite_false,
    neg_zero, zero_div, exp_zero, one_mul, mul_one]
  linear_combination 2 * h + 2 * hp + 2 * hr

@[expose] public def five : Gauge where
  k := 5
  d := 4/5
  slope := 0.5508
  bits := 70
  lower := by decide
  reserve := 4
  loss := 1
  rlo := by norm_num
  rhi := by norm_num
  dlow := by norm_num
  dhigh := by norm_num
  enough := by norm_num
  cap := by norm_num
  gain := gauge_gain (a := 1.38564) (by norm_num) (by norm_num) (by norm_num)
  grow := by norm_num
  size := by norm_num; linarith only [log_two_gt_d9]
  cutoff := by norm_num; linarith only [log_two_gt_d9]

@[expose] public def seven : Gauge where
  k := 7
  d := 6/7
  slope := 0.5766
  bits := 47
  lower := by decide
  reserve := 4
  loss := 1
  rlo := by norm_num
  rhi := by norm_num
  dlow := by norm_num
  dhigh := by norm_num
  enough := by norm_num
  cap := by norm_num
  gain := gauge_gain (a := 1.3997) (by norm_num) (by norm_num) (by norm_num)
  grow := by norm_num
  size := by norm_num; linarith only [log_two_gt_d9]
  cutoff := by norm_num; linarith only [log_two_gt_d9]


@[expose] public def sharpEven : Gauge where
  k := 7
  d := 6/7
  slope := 0.5767
  bits := 40
  lower := by decide
  reserve := 7/2
  loss := 0.519
  rlo := by norm_num
  rhi := by norm_num
  dlow := by norm_num
  dhigh := by norm_num
  enough := by norm_num
  cap := by norm_num
  gain := gauge_gain (a := 1.3997) (by norm_num) (by norm_num) (by norm_num)
  grow := by norm_num
  size := by norm_num; linarith only [log_two_gt_d9]
  cutoff := by norm_num; linarith only [log_two_gt_d9]

end OAI.NumberTheory.Beal.Cyclic.Fiber
end
