module
public import Erdos796.MertensExplicitUpper

/-!
# A sharper upper bound for the Meissel–Mertens constant

Beyond the cutoff at 100, integral comparison starting at 4 saves at least
0.95 per term in the log-factorial estimate. The proper prime powers up to
100 save a further 0.53. We retain their integer multiplicities.
-/

@[expose] public section
namespace Erdos796

open Real Finset
open ArithmeticFunction hiding log

private theorem log_hundred_bounds : 1 ≤ log 100 ∧ log 100 < 2303 / 500 := by
  rw [show (100 : ℝ) = (2 * 5) ^ 2 by norm_num, log_pow,
    log_mul (by norm_num) (by norm_num)]
  norm_num
  constructor
  · linarith [log_two_gt_d9, log_five_gt_d9]
  · linarith [log_two_lt_d9, log_five_lt_d9]

private theorem sum_log_le_of_hundred (x : ℝ) (hx : 100 ≤ x) :
    ∑ d ∈ Ioc 0 ⌊x⌋₊, log d ≤ x * log x - 95 / 100 * x := by
  have hn : 4 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hn' : (4 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hn
  have hnx := Nat.floor_le (show 0 ≤ x by linarith)
  have hlog := log_le_log (show 0 < (⌊x⌋₊ : ℝ) by linarith) hnx
  have hint := MonotoneOn.sum_le_integral_Ico hn (f := log)
    (strictMonoOn_log.monotoneOn.mono (by
      intro t ht
      simp only [Set.mem_Icc, Nat.cast_ofNat] at ht
      change 0 < t
      linarith [ht.1]))
  rw [integral_log, Nat.cast_ofNat] at hint
  have hprod : ⌊x⌋₊ * (log ⌊x⌋₊ - 1) ≤ x * (log x - 1) := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 100) hx
    exact (mul_le_mul_of_nonneg_left (show log ⌊x⌋₊ - 1 ≤ log x - 1 by linarith) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hnx (by linarith [log_hundred_bounds.1]))
  have ht := log_le_sub_one_of_pos (show 0 < x / 100 by linarith)
  rw [log_div (by linarith) (by norm_num)] at ht
  have hsmall : ∑ i ∈ Ico (1 : ℕ) 4, log i ≤ 4 * log 4 - 4 + 1 / 4 := by
    rw [show Ico (1 : ℕ) 4 = {1, 2, 3} by decide, show (4 : ℝ) = 2 ^ 2 by norm_num,
      log_pow]
    norm_num
    linarith [log_two_gt_d9, log_three_lt_d9]
  rw [show Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ by rfl,
    ← sum_Ico_add_eq_sum_Icc (show 1 ≤ ⌊x⌋₊ by omega),
    ← sum_Ico_consecutive _ (by decide : 1 ≤ 4) hn]
  linarith [log_hundred_bounds.2]

private def properPowers : Finset ℕ := {4, 8, 16, 32, 64, 9, 27, 81, 25, 49}

private noncomputable def weight (n : ℕ) : ℝ :=
  ((100 / n : ℕ) : ℝ) / (((100 / n : ℕ) : ℝ) + 1)

private theorem weight_le_floor (x : ℝ) (hx : 100 ≤ x) (n : ℕ) :
    weight n * (x / n) ≤ ⌊x / n⌋₊ := by
  have hk : 100 / n ≤ ⌊x / n⌋₊ := by
    rw [Nat.floor_div_natCast]
    exact Nat.div_le_div_right (Nat.le_floor (by push_cast; exact hx))
  have hk' : ((100 / n : ℕ) : ℝ) ≤ ⌊x / n⌋₊ := by exact_mod_cast hk
  unfold weight
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (x / n)).le
    (Nat.cast_nonneg (α := ℝ) (100 / n))]

private theorem properPowers_lower :
    (53 : ℝ) / 100 ≤ ∑ n ∈ properPowers, vonMangoldt n * weight n / n := by
  have h7 := log_le_log (by norm_num : (0 : ℝ) < 2 * 3) (by norm_num : (2 : ℝ) * 3 ≤ 7)
  rw [log_mul (by norm_num) (by norm_num)] at h7
  norm_num [properPowers, weight, vonMangoldt_apply]
  simp (disch := decide +kernel) only [if_pos]
  linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9]

private theorem properPowers_contribution (x : ℝ) (hx : 100 ≤ x) :
    53 / 100 * x ≤
      ∑ d ∈ Ioc 0 ⌊x⌋₊ with ¬ Nat.Prime d, vonMangoldt d * ⌊x / d⌋₊ := by
  have hsub : properPowers ⊆ (Ioc 0 ⌊x⌋₊).filter (fun n : ℕ => ¬ Nat.Prime n) := by
    have hs : properPowers ⊆ (Ioc 0 100).filter (fun n : ℕ => ¬ Nat.Prime n) := by
      decide +kernel
    have h100 : 100 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; exact hx)
    exact hs.trans (filter_subset_filter _ (Ioc_subset_Ioc_right h100))
  refine (mul_le_mul_of_nonneg_right properPowers_lower (show 0 ≤ x by linarith)).trans ?_
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun n _ _ => mul_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)))
  refine sum_le_sum fun n _ => ?_
  rw [show vonMangoldt n * weight n / n * x = vonMangoldt n * (weight n * (x / n)) by ring]
  exact mul_le_mul_of_nonneg_left (weight_le_floor x hx n) vonMangoldt_nonneg

/-- A kernel-checked upper bound using the original finite certificate at 100. -/
theorem mertensM_lt_twenty_one_fortieths : Mertens.M < (21 : ℝ) / 40 := by
  have hsave : (408 : ℝ) / 1000 < (95 / 100 + 53 / 100 + 2 / 5) / log 100 := by
    rw [lt_div_iff₀ (log_pos (by norm_num : (1 : ℝ) < 100))]
    linarith [log_hundred_bounds.2]
  linarith [mertensM_lt_of_savings (95 / 100) (53 / 100)
    sum_log_le_of_hundred properPowers_contribution]

theorem mertensM_lt_three_fifths : Mertens.M < (3 : ℝ) / 5 :=
  mertensM_lt_twenty_one_fortieths.trans (by norm_num)

end Erdos796
