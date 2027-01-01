import AntiInductiveDice.PolynomialBounds

namespace AntiInductiveDice
open Complex
noncomputable section

theorem v_local {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1/2) :
    2/5*t^2 ≤ 1-Real.cos t ∧ 1-Real.cos t ≤ t^2/2 ∧ 1-Real.cos t ≤ 1/8 := by
  have hs : t^2 ≤ 1/4 := by nlinarith
  have h4 : t^4 ≤ t^2/4 := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hs)]
  have hc := Real.cos_le_one_sub_sq_div_two_add_pow_four t
  have hl := Real.one_sub_sq_div_two_le_cos (x := t)
  constructor
  · nlinarith
  constructor <;> linarith

theorem local_bounds {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1/2) :
    0 < (phi t).re ∧ 1-6*t^2 ≤ (phi t).re ∧
    t^3/20 ≤ (phi t).im ∧ (phi t).im ≤ t^3/9 ∧
    ‖phi t‖ ≤ Real.exp (-(12/5)*t^2) := by
  obtain ⟨hv1,hv2,hv3⟩ := v_local h0 h1
  let v := 1-Real.cos t
  have hv0 : 0 ≤ v := by dsimp [v]; nlinarith [sq_nonneg t]
  have hR := R_pos v hv0 hv3
  have hR' := R_lower v hv0 hv3
  have hB := B_lower v hv0 hv3
  have hB' := B_upper v hv0 hv3
  have hs : 9/10*t ≤ Real.sin t := by
    have h3 : t^3 ≤ t/4 := by
      have ht2 : t^2 ≤ 1/4 := by nlinarith
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr ht2)]
    nlinarith [Real.sin_ge_sub_cube h0]
  have hs' := Real.sin_le h0
  have hsn : 0 ≤ Real.sin t := by linarith
  have hBn : 0 ≤ B v := by linarith
  have hlow : t^3/20 ≤ Real.sin t * B v := by
    have h := mul_le_mul hs hB (by linarith : 0 ≤ v/6) hsn
    have h' := mul_le_mul_of_nonneg_left hv1 (show 0 ≤ 9/10*t/6 by positivity)
    dsimp [v] at *
    nlinarith only [h,h',pow_nonneg h0 3]
  have hupp : Real.sin t * B v ≤ t^3/9 := by
    have h := mul_le_mul hs' hB' hBn h0
    have h' := mul_le_mul_of_nonneg_left hv2 (show 0 ≤ 2*t/9 by positivity)
    dsimp [v] at *
    nlinarith only [h,h',pow_nonneg h0 3]
  have hn := N_local v hv0 hv3
  have hsq := phi_norm_sq t
  have hnn : 0 ≤ 1-6*v := by linarith
  have hr : ‖phi t‖ ≤ 1-6*v := by
    apply le_of_sq_le_sq _ hnn
    dsimp [v] at hn ⊢
    linarith
  have hr' : 1-6*v ≤ 1-(12/5)*t^2 := by dsimp [v]; linarith
  refine ⟨?_,?_,?_,?_,hr.trans (hr'.trans (by linarith [Real.add_one_le_exp (-(12/5)*t^2)]))⟩
  · change 0 < R v; linarith
  · change 1-6*t^2 ≤ R v; dsimp [v] at *; linarith
  · exact hlow
  · exact hupp

theorem far_bounds {t : ℝ} (h0 : 1/2 ≤ t) (h1 : t ≤ Real.pi) : ‖phi t‖ ≤ 1/2 := by
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num : 0 ≤ (1/2 : ℝ)) h1 h0
  have hc' := Real.cos_le_one_sub_sq_div_two_add_pow_four (1/2 : ℝ)
  have hv : 3/25 ≤ 1-Real.cos t := by norm_num at hc'; linarith
  have hv' : 1-Real.cos t ≤ 2 := by linarith [Real.neg_one_le_cos t]
  have hn := N_far _ hv hv'
  have hn' := phi_norm_sq t
  apply le_of_sq_le_sq _ (by norm_num)
  linarith
end
end AntiInductiveDice
