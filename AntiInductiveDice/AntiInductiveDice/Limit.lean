import AntiInductiveDice.Scaling
import AntiInductiveDice.Result

namespace AntiInductiveDice
open MeasureTheory Filter Topology
noncomputable section

private def bound (x : ℝ) := x^2 * Real.exp (-1*x^2) + 8*Real.exp (-(1/32)*x^2)

private theorem bound_integrable : IntegrableOn bound (Set.Ioi 0) := by
  have h : IntegrableOn (fun x : ℝ => x^2*Real.exp (-1*x^2)) (Set.Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_sq
      (b := (1:ℝ)) (by norm_num) (s := (2:ℝ)) (by norm_num)
  exact h.add (((integrable_exp_neg_mul_sq (b := (1/32:ℝ)) (by norm_num)).const_mul
    (8:ℝ)).integrableOn)

private theorem H_dom {t : ℝ} (ht : 0 < t) (hp : t < Real.pi) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (he : (n:ℝ)*t^2 = x^2) : |H n t| ≤ bound x := by
  rw [H_weight ht hp, abs_mul, abs_of_nonneg (weight_bounds ht hp).1]
  have hw := weight_bounds ht hp
  unfold bound
  by_cases hh : t ≤ 1/2
  · obtain ⟨_,_,hi,hi',hr⟩ := local_bounds ht.le hh
    have hb : 0 ≤ (phi t).im := le_trans (by positivity) hi
    have hu := im_power_bound (phi t) n
    rw [abs_of_nonneg hb] at hu
    have hpow : ‖phi t‖^(n-1) ≤ Real.exp (-1*x^2) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hr (n-1)).trans ?_
      rw [← Real.exp_natCast_mul, Real.exp_le_exp, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hh' : (2:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith only [he, sq_nonneg t, mul_le_mul_of_nonneg_right hh' (sq_nonneg t)]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine (mul_le_mul hw.2 hu (abs_nonneg _) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n)) hi' hb (by positivity))
      (by positivity : 0 ≤ 4/t)).trans ?_
    calc
      _ = 4/9*x^2*Real.exp (-1*x^2) := by rw [← he]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg x]) (by positivity)
  · have hw' : weight t ≤ 8 := hw.2.trans (by apply (div_le_iff₀ ht).mpr; linarith)
    have h := Complex.abs_im_le_norm (phi t^n)
    rw [norm_pow] at h
    have hr : ‖phi t‖ ≤ Real.exp (-(1/32)*t^2) := by
      refine (far_bounds (le_of_not_ge hh) hp.le).trans ?_
      have h4 := hp.trans Real.pi_lt_four
      nlinarith [Real.add_one_le_exp (-(1/32)*t^2)]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    refine mul_le_mul hw' (h.trans ?_) (abs_nonneg _) (by norm_num)
    refine (pow_le_pow_left₀ (norm_nonneg _) hr n).trans ?_
    rw [← Real.exp_natCast_mul, ← he]
    exact le_of_eq (by congr 1; ring)

private def window (n : ℕ) : ℝ → ℝ :=
  (Set.Ioo 0 (Real.pi * Real.sqrt n)).indicator (fun x => H n (scale x n))

private theorem window_integral {n : ℕ} (hn : 0 < n) :
    (∫ x in Set.Ioi (0:ℝ), window n x) =
      Real.sqrt n * (Real.pi * (difference n : ℝ) / (36:ℝ)^n) := by
  have hs : 0 < Real.sqrt (n:ℝ) := by positivity
  unfold window scale
  rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_comp_div _ hs.ne', zero_div, mul_div_cancel_right₀ _ hs.ne',
    H_integral, smul_eq_mul]

theorem fourier_limit :
    Tendsto (fun n : ℕ => Real.sqrt n * (Real.pi * (difference n : ℝ) / (36:ℝ)^n))
      atTop (𝓝 (∫ x in Set.Ioi (0:ℝ), x^2/6 * Real.exp (-(61/12)*x^2))) := by
  suffices h : Tendsto (fun n => ∫ x in Set.Ioi (0:ℝ), window n x)
      atTop (𝓝 (∫ x in Set.Ioi (0:ℝ), x^2/6 * Real.exp (-(61/12)*x^2))) by
    exact h.congr' ((eventually_gt_atTop 0).mono fun _ hn => window_integral hn)
  apply tendsto_integral_filter_of_dominated_convergence bound _ _ bound_integrable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    change 0 < x at hx
    refine (scaled_H_limit hx).congr' ?_
    filter_upwards [eventually_gt_atTop 0, (scale_zero x).eventually
      (gt_mem_nhds Real.pi_pos)] with n hn h
    exact (Set.indicator_of_mem (show x ∈ Set.Ioo 0 (Real.pi * Real.sqrt n) from
      ⟨hx, (div_lt_iff₀ (by positivity : 0 < Real.sqrt (n:ℝ))).mp h⟩) (fun y => H n (scale y n))).symm
  · refine Eventually.of_forall fun n => ?_
    have hc : Continuous (fun x => H n (scale x n)) :=
      (H_cont n).comp (continuous_id.div_const _)
    exact hc.aestronglyMeasurable.indicator measurableSet_Ioo
  · filter_upwards [eventually_ge_atTop 2] with n hn
    refine Eventually.of_forall fun x => ?_
    have hn' : 0 < n := by omega
    unfold window
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ Set.Ioo 0 (Real.pi * Real.sqrt n)
    · rw [Set.indicator_of_mem hx]
      have hx' := hx.1
      exact H_dom (by positivity)
        ((div_lt_iff₀ (by positivity : 0 < Real.sqrt (n:ℝ))).mpr hx.2) hn (scale_sq x hn')
    · rw [Set.indicator_of_notMem hx, abs_zero]
      unfold bound
      positivity

theorem gauss2 (a : ℝ) (ha : 0 < a) :
    (∫ x in Set.Ioi (0:ℝ), x^2*Real.exp (-a*x^2)) =
      Real.sqrt Real.pi / (4*a*Real.sqrt a) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := (2:ℝ)) (q := (2:ℝ))
    (b := a) (by norm_num) (by norm_num) ha
  have hg : Real.Gamma (3/2) = Real.sqrt Real.pi/2 := by
    have h' := Real.Gamma_nat_add_half 1
    norm_num [Nat.doubleFactorial] at h'
    convert h' using 1
  norm_num [Real.rpow_natCast] at h
  have hr : a^(-(3/2):ℝ) = (a*Real.sqrt a)⁻¹ := by
    rw [Real.rpow_neg ha.le, show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add ha,
      ← Real.sqrt_eq_rpow, Real.rpow_one]
  rw [hg, hr] at h
  simp only [neg_mul]
  rw [h]
  ring

private theorem normalize_gaussian {v : ℝ} (hv : 0 < v) :
    (Real.sqrt Real.pi / (4*(v/2)*Real.sqrt (v/2)) / 6) / Real.pi =
    1 / (6 * Real.sqrt (2*Real.pi) * v^((3:ℝ)/2)) := by
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_div hv.le,
    show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add hv, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hp := Real.pi_pos
  field_simp
  nlinarith [Real.sq_sqrt hp.le, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- Strict wins, with ties contributing zero. -/
theorem win_gap_limit :
    Tendsto (fun n : ℕ => Real.sqrt n * ((probB n : ℝ) - (probA n : ℝ))) atTop
      (𝓝 (1 / (6 * Real.sqrt (2*Real.pi) * (61/6:ℝ)^((3:ℝ)/2)))) := by
  have h := fourier_limit.div_const Real.pi
  have he : (∫ x in Set.Ioi (0:ℝ), x^2/6 * Real.exp (-(61/12)*x^2)) =
      Real.sqrt Real.pi / (4*((61/6)/2)*Real.sqrt ((61/6)/2)) / 6 := by
    rw [← gauss2 _ (by norm_num : (0:ℝ) < (61/6)/2), ← integral_div]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by ring_nf)
  rw [he, normalize_gaussian (by norm_num : (0:ℝ) < 61/6)] at h
  refine h.congr (fun n => ?_)
  rw [difference_eq_wins]
  unfold probA probB
  push_cast
  have hp := Real.pi_pos
  field_simp

end
end AntiInductiveDice
