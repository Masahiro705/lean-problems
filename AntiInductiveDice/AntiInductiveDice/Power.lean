import AntiInductiveDice.Bounds

namespace AntiInductiveDice
open scoped BigOperators
open Complex
noncomputable section

theorem im_pow_polar (z : ℂ) (n : ℕ) :
    (z^n).im = ‖z‖^n * Real.sin ((n:ℝ)*z.arg) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [mul_pow, ← Complex.exp_nat_mul, Complex.mul_im]
  norm_num [Complex.exp_im, Complex.exp_re, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]

theorem im_pow_lower (z : ℂ) (n : ℕ) (hn : 3 ≤ n) (hr : 0 < z.re) (hb : 0 ≤ z.im) :
    (n:ℝ)*‖z‖^(n-1)*z.im - (4/3)*(n:ℝ)^3*z.im^3*‖z‖^(n-3) ≤ (z^n).im := by
  let r := ‖z‖
  let a := z.arg
  have hr' : 0 < r := lt_of_lt_of_le hr (Complex.re_le_norm z)
  have ha : 0 ≤ a := Complex.arg_nonneg_iff.mpr hb
  have ha' : a ≤ Real.pi/2 := Complex.arg_le_pi_div_two_iff.mpr (Or.inl hr.le)
  have hsin : r*Real.sin a = z.im := Complex.norm_mul_sin_arg z
  have h1 : z.im ≤ r*a := by
    rw [← hsin]
    exact mul_le_mul_of_nonneg_left (Real.sin_le ha) hr'.le
  have h2 : r*a ≤ 2*z.im := by
    have h := Real.mul_le_sin ha ha'
    have h' : a ≤ 2*Real.sin a := by
      have hh : Real.pi > 0 := Real.pi_pos
      have hh' := (div_mul_eq_mul_div (2:ℝ) Real.pi a).symm
      have h₁ : 2*a ≤ Real.sin a * Real.pi := by
        apply (div_le_iff₀ hh).mp
        rwa [← div_mul_eq_mul_div]
      have h₂ : Real.sin a * Real.pi ≤ Real.sin a * 4 :=
        mul_le_mul_of_nonneg_left Real.pi_lt_four.le (Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith [ha', Real.pi_pos]))
      linarith
    rw [← hsin]
    nlinarith [mul_le_mul_of_nonneg_left h' hr'.le]
  have hpow1 : r^n = r^(n-1)*r := by
    conv_lhs => rw [show n = (n-1)+1 by omega, pow_succ]
  have hpow3 : r^n = r^(n-3)*r^3 := by
    conv_lhs => rw [show n = (n-3)+3 by omega, pow_add]
  have hmain : (n:ℝ)*r^(n-1)*z.im ≤ r^n*((n:ℝ)*a) := by
    rw [hpow1]
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (n:ℝ)*r^(n-1) by positivity)
    nlinarith only [this]
  have hcube : (r*a)^3 ≤ (2*z.im)^3 :=
    pow_le_pow_left₀ (mul_nonneg hr'.le ha) h2 3
  have herr : r^n*((n:ℝ)*a)^3/6 ≤ (4/3)*(n:ℝ)^3*z.im^3*r^(n-3) := by
    rw [hpow3]
    have := mul_le_mul_of_nonneg_left hcube (show 0 ≤ (n:ℝ)^3*r^(n-3)/6 by positivity)
    nlinarith only [this]
  have hsin' := Real.sin_ge_sub_cube (show 0 ≤ (n:ℝ)*a by positivity)
  have h := mul_le_mul_of_nonneg_left hsin' (show 0 ≤ r^n by positivity)
  rw [im_pow_polar]
  change _ ≤ r^n * Real.sin ((n:ℝ)*a)
  linarith [show r^n * ((n:ℝ)*a-((n:ℝ)*a)^3/6) =
    r^n*((n:ℝ)*a)-r^n*((n:ℝ)*a)^3/6 by ring]
end
end AntiInductiveDice
