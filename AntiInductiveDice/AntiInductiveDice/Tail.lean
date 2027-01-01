import AntiInductiveDice.Fourier
import AntiInductiveDice.Power
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace AntiInductiveDice
open MeasureTheory intervalIntegral
open scoped BigOperators
noncomputable section

def weight (t : ℝ) : ℝ := (1+Real.cos t)/Real.sin t

theorem weight_eq (t : ℝ) (ht : 0 < t) (hp : t < Real.pi) :
    weight t = Real.cos (t/2)/Real.sin (t/2) := by
  have hs : 0 < Real.sin (t/2) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hc : 0 < Real.cos (t/2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  unfold weight
  have h1 : Real.sin t = 2*Real.sin (t/2)*Real.cos (t/2) := by
    conv_lhs => rw [show t = 2*(t/2) by ring, Real.sin_two_mul]
  have h2 : 1+Real.cos t = 2*Real.cos (t/2)^2 := by
    conv_lhs => rw [show t = 2*(t/2) by ring, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (t/2)]
  rw [h1,h2]
  field_simp

theorem weight_bounds {t : ℝ} (ht : 0 < t) (hp : t < Real.pi) :
    0 ≤ weight t ∧ weight t ≤ 4/t := by
  rw [weight_eq t ht hp]
  have hs : 0 < Real.sin (t/2) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hc : 0 < Real.cos (t/2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have h := Real.mul_le_sin (show 0 ≤ t/2 by positivity) (show t/2 ≤ Real.pi/2 by linarith)
  have h' : t/4 ≤ Real.sin (t/2) := by
    have hp' : 0 < Real.pi := Real.pi_pos
    have h₁ : t ≤ Real.sin (t/2)*Real.pi := by
      apply (div_le_iff₀ hp').mp
      convert h using 1 <;> ring
    have h₂ := mul_le_mul_of_nonneg_left Real.pi_lt_four.le hs.le
    linarith
  refine ⟨by positivity,?_⟩
  apply (div_le_div_iff₀ hs ht).mpr
  have h₁ := mul_le_mul_of_nonneg_right (Real.cos_le_one (t/2)) ht.le
  nlinarith

theorem weight_lower {t : ℝ} (ht : 0 < t) (hh : t ≤ 1/2) : 1/t ≤ weight t := by
  have hp : t < Real.pi := by linarith [Real.pi_gt_three]
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht hp
  have hc : 0 ≤ Real.cos t := by
    have h := Real.one_sub_sq_div_two_le_cos (x := t)
    nlinarith
  unfold weight
  apply (div_le_div_iff₀ ht hs).mpr
  have h := Real.sin_le ht.le
  nlinarith [mul_nonneg hc ht.le]

theorem H_weight {n : ℕ} {t : ℝ} (ht : 0 < t) (hp : t < Real.pi) :
    H n t = weight t * (phi t^n).im := by
  have hs : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht hp).ne'
  unfold weight
  rw [show (1+Real.cos t) / Real.sin t * (phi t^n).im =
    (1+Real.cos t) * (phi t^n).im / Real.sin t by ring]
  exact (eq_div_iff hs).mpr (H_mul_sin n t)
-- Continuous majorants, extending smoothly at the two endpoints.
def M (n : ℕ) (t : ℝ) : ℝ := (n:ℝ)/20*t^2*max 0 (1-6*(n:ℝ)*t^2)
def E (n : ℕ) (t : ℝ) : ℝ := 16/2187*(n:ℝ)^3*t^8*Real.exp (-2*(n:ℝ)*t^2)

theorem M_cont (n : ℕ) : Continuous (M n) := by unfold M; fun_prop
theorem E_cont (n : ℕ) : Continuous (E n) := by unfold E; fun_prop

theorem local_H {n : ℕ} (hn : 32 ≤ n) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) :
    M n t - E n t ≤ H n t := by
  have hp : t < Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨hre,hre',hib,hib',hnorm⟩ := local_bounds ht.le ht'
  let r := ‖phi t‖
  let b := (phi t).im
  have hr : 0 ≤ r := norm_nonneg _
  have hb : 0 ≤ b := by dsimp [b]; nlinarith [pow_nonneg ht.le 3]
  have hpow := im_pow_lower (phi t) n (by omega) hre hb
  have hw := weight_bounds ht hp
  have hW := weight_lower ht ht'
  have hn' : (32:ℝ) ≤ n := by exact_mod_cast hn
  have hmax : max 0 (1-6*(n:ℝ)*t^2) ≤ r^(n-1) := by
    apply max_le
    · positivity
    · by_cases h : 0 ≤ 1-6*(n:ℝ)*t^2
      · have hbase : 0 ≤ 1-6*t^2 := by
          have := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ n by linarith) (sq_nonneg t)
          nlinarith
        have hbase' : 1-6*t^2 ≤ r := hre'.trans (Complex.re_le_norm _)
        have hp' := pow_le_pow_left₀ hbase hbase' (n-1)
        have hb' := one_add_mul_le_pow (show (-2:ℝ) ≤ -6*t^2 by nlinarith) (n-1)
        have hcast : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
        have hm := mul_le_mul_of_nonneg_right hcast (show 0 ≤ 6*t^2 by positivity)
        have hbr : 1-6*(n:ℝ)*t^2 ≤ (1-6*t^2)^(n-1) := by
          rw [show 1-6*t^2 = 1+(-6*t^2) by ring]
          nlinarith only [hb',hm]
        exact hbr.trans hp'
      · exact le_trans (le_of_not_ge h) (pow_nonneg hr _)
  have hterm : M n t ≤ weight t * ((n:ℝ)*r^(n-1)*b) := by
    have hnb : 0 ≤ (n:ℝ)*r^(n-1) := by positivity
    have hterm₁ := mul_le_mul (mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg n)) hib
      (by positivity : 0 ≤ t^3/20) hnb
    have hm : 0 ≤ (n:ℝ)*max 0 (1-6*(n:ℝ)*t^2)*(t^3/20) := by positivity
    have hterm₂ := mul_le_mul hW hterm₁ hm hw.1
    have he : 1/t*((n:ℝ)*max 0 (1-6*(n:ℝ)*t^2)*(t^3/20)) = M n t := by
      unfold M
      field_simp
    rwa [he] at hterm₂
  have hexp : r^(n-3) ≤ Real.exp (-2*(n:ℝ)*t^2) := by
    have h₁ := pow_le_pow_left₀ hr hnorm (n-3)
    rw [← Real.exp_nat_mul] at h₁
    refine h₁.trans (Real.exp_le_exp.mpr ?_)
    have hcast : ((n-3:ℕ):ℝ) = (n:ℝ)-3 := by norm_num [Nat.cast_sub (show 3 ≤ n by omega)]
    rw [hcast]
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-32 by linarith) (sq_nonneg t)]
  have herr : weight t * ((4/3)*(n:ℝ)^3*b^3*r^(n-3)) ≤ E n t := by
    have hb3 := pow_le_pow_left₀ hb hib' 3
    have h₁ := mul_le_mul hb3 hexp (pow_nonneg hr _) (by positivity : 0 ≤ (t^3/9)^3)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 4/3*(n:ℝ)^3 by positivity)
    have h₃ := mul_le_mul hw.2 h₂ (show 0 ≤ 4/3*(n:ℝ)^3*(b^3*r^(n-3)) by positivity) (by positivity : 0 ≤ 4/t)
    have he : 4/t*(4/3*(n:ℝ)^3*((t^3/9)^3*Real.exp (-2*(n:ℝ)*t^2))) = E n t := by
      unfold E
      field_simp
      ring
    rw [he] at h₃
    nlinarith only [h₃]
  have h := mul_le_mul_of_nonneg_left hpow hw.1
  rw [H_weight ht hp]
  change _ ≤ weight t * (phi t^n).im
  dsimp [r,b] at hterm herr
  linarith [show weight t*((n:ℝ)*‖phi t‖^(n-1)*(phi t).im -
      4/3*(n:ℝ)^3*(phi t).im^3*‖phi t‖^(n-3)) =
      weight t*((n:ℝ)*‖phi t‖^(n-1)*(phi t).im) -
      weight t*(4/3*(n:ℝ)^3*(phi t).im^3*‖phi t‖^(n-3)) by ring]

theorem far_H {n : ℕ} {t : ℝ} (ht : 1/2 < t) (hp : t < Real.pi) :
    -8*(1/2:ℝ)^n ≤ H n t := by
  have hr := far_bounds ht.le hp.le
  have hp' : 0 < t := by linarith
  have hw := weight_bounds hp' hp
  have hw' : weight t ≤ 8 := hw.2.trans (by
    apply (div_le_iff₀ hp').mpr; linarith)
  have him := Complex.abs_im_le_norm (phi t^n)
  rw [norm_pow] at him
  have hnorm := pow_le_pow_left₀ (norm_nonneg _) hr n
  have h₁ : -(1/2:ℝ)^n ≤ (phi t^n).im := by
    have := neg_abs_le (phi t^n).im
    linarith
  rw [H_weight hp' hp]
  have h₂ := mul_le_mul_of_nonneg_left h₁ hw.1
  have h₃ := mul_le_mul_of_nonneg_right hw' (show 0 ≤ (1/2:ℝ)^n by positivity)
  linarith

end
end AntiInductiveDice
