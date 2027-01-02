import AntiInductiveDice.Tail
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace AntiInductiveDice
open Filter Topology
noncomputable section

/-- The imaginary part of a power, with no restriction on the phase. -/
theorem im_power_bound (z : ℂ) (n : ℕ) :
    |(z^n).im| ≤ n * ‖z‖^(n-1) * |z.im| := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [pow_succ z (m+1), Complex.mul_im]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have hr := Complex.abs_re_le_norm (z^(m+1))
      rw [norm_pow] at hr
      refine (add_le_add (mul_le_mul_of_nonneg_right hr (abs_nonneg _))
        (mul_le_mul ih (Complex.abs_re_le_norm z) (abs_nonneg _) (by positivity))).trans ?_
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
      exact le_of_eq (by ring)

def scale (x : ℝ) (n : ℕ) := x / Real.sqrt n

theorem scale_zero (x : ℝ) : Tendsto (scale x) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem scale_sq (x : ℝ) {n : ℕ} (hn : 0 < n) : (n:ℝ)*scale x n^2 = x^2 := by
  unfold scale
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp

private theorem v_limit (x : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)*(1-Real.cos (scale x n))) atTop (𝓝 (x^2/2)) := by
  have h : Tendsto (fun n => x^2/2 - x^2*(scale x n)^2/24) atTop (𝓝 (x^2/2)) := by
    simpa using (tendsto_const_nhds (x := x^2/2) (f := (atTop : Filter ℕ))).sub
      (((scale_zero x).pow 2 |>.const_mul (x^2)).div_const 24)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hc := Real.cos_le_one_sub_sq_div_two_add_pow_four (scale x n)
    have h1 := scale_sq x hn
    have h2 := congrArg (fun y : ℝ => y * scale x n^2) h1
    nlinarith only [h1, h2, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) n)]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hc := Real.one_sub_sq_div_two_le_cos (x := scale x n)
    nlinarith only [scale_sq x hn, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) n)]

private def Nquot (v : ℝ) := -256*v^10/27 + 1024*v^9/9 - 16192*v^8/27 +
  49216*v^7/27 - 285544*v^6/81 + 365620*v^5/81 - 34750*v^4/9 + 176443*v^3/81 -
  21196*v^2/27 + 685*v/4 - 61/3
private def Bquot (v : ℝ) := 8*v^4/9 - 8*v^3/3 + 16*v^2/9 + v/9 + 1/6

private theorem scaled_polynomials (x : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)*(‖phi (scale x n)‖^2-1)) atTop (𝓝 (-(61/6)*x^2)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)*B (1-Real.cos (scale x n))) atTop (𝓝 (x^2/12)) := by
  have hv : Tendsto (fun n => 1-Real.cos (scale x n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ((Real.continuous_cos.tendsto 0).comp (scale_zero x))
  have hn : Continuous Nquot := by unfold Nquot; fun_prop
  have hb : Continuous Bquot := by unfold Bquot; fun_prop
  constructor
  · have h := (v_limit x).mul ((hn.tendsto 0).comp hv)
    rw [show x^2/2*Nquot 0 = -(61/6)*x^2 by unfold Nquot; ring] at h
    refine h.congr (fun n => ?_)
    simp only [Function.comp_apply, phi_norm_sq, Nquot, N]
    ring
  · have h := (v_limit x).mul ((hb.tendsto 0).comp hv)
    rw [show x^2/2*Bquot 0 = x^2/12 by unfold Bquot; ring] at h
    refine h.congr (fun n => ?_)
    simp only [Function.comp_apply, Bquot, B]
    ring

private theorem radial_limit (x : ℝ) :
    Tendsto (fun n : ℕ => ‖phi (scale x n)‖^(n-1)) atTop
      (𝓝 (Real.exp (-(61/12)*x^2))) := by
  have hr : Tendsto (fun n => ‖phi (scale x n)‖) atTop (𝓝 1) := by
    have hc : Continuous (fun t => Real.sqrt (N (1-Real.cos t))) := by
      unfold N
      fun_prop
    have h := (hc.tendsto 0).comp (scale_zero x)
    rw [show Real.sqrt (N (1-Real.cos 0)) = 1 by norm_num [N]] at h
    refine h.congr (fun n => ?_)
    simp only [Function.comp_apply, ← phi_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have h := (scaled_polynomials x).1.div (hr.add_const 1) (by norm_num)
  rw [show -(61/6)*x^2 / (1+1) = -(61/12)*x^2 by ring] at h
  have hd : Tendsto (fun n : ℕ => (n:ℝ)*(‖phi (scale x n)‖-1)) atTop
      (𝓝 (-(61/12)*x^2)) := by
    refine h.congr (fun n => ?_)
    apply (div_eq_iff (by positivity : ‖phi (scale x n)‖+1 ≠ 0)).mpr
    ring
  have hp := Real.tendsto_one_add_pow_exp_of_tendsto
    (g := fun n => ‖phi (scale x n)‖-1) hd
  simp only [add_sub_cancel] at hp
  have hq := hp.div hr one_ne_zero
  rw [div_one] at hq
  refine hq.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hr.eventually (lt_mem_nhds zero_lt_one)] with n hn hr'
  apply (div_eq_iff (ne_of_gt hr')).mpr
  rw [← pow_succ, Nat.sub_add_cancel hn]

private theorem local_squeeze {t : ℝ} (ht : 0 < t) (hh : t ≤ 1/2) {n : ℕ} (hn : 3 ≤ n) :
    let p := (1+Real.cos t)*((n:ℝ)*B (1-Real.cos t))
    let u := p*‖phi t‖^(n-1)
    u - 4/3*p*((n:ℝ)*(phi t).im)^2 ≤ H n t ∧ H n t ≤ u := by
  have hp : t < Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨hre,_,hi,_,hr⟩ := local_bounds ht.le hh
  have hb : 0 ≤ (phi t).im := le_trans (by positivity) hi
  have hw := (weight_bounds ht hp).1
  have hs := (Real.sin_pos_of_pos_of_lt_pi ht hp).ne'
  have e : (1+Real.cos t)*((n:ℝ)*B (1-Real.cos t)) =
      weight t * n * (phi t).im := by
    change _ = ((1+Real.cos t)/Real.sin t) * n * (Real.sin t*B (1-Real.cos t))
    field_simp
  have hr1 : ‖phi t‖ ≤ 1 := hr.trans (Real.exp_le_one_iff.mpr (by nlinarith))
  have h1 := mul_le_mul_of_nonneg_left (im_pow_lower (phi t) n hn hre hb) hw
  have h2 := im_power_bound (phi t) n
  rw [abs_of_nonneg hb] at h2
  have h3 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2) hw
  have h4 := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := n-3) (norm_nonneg _) hr1)
    (show 0 ≤ weight t * (4/3)*(n:ℝ)^3*(phi t).im^3 by positivity)
  dsimp only
  rw [e, H_weight ht hp]
  constructor <;> nlinarith only [h1,h3,h4]

/-- The local limit of the continuous Fourier integrand. -/
theorem scaled_H_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => H n (scale x n)) atTop (𝓝 (x^2/6*Real.exp (-(61/12)*x^2))) := by
  have hb := (scaled_polynomials x).2
  have hc := (tendsto_const_nhds (x := (1:ℝ))).add ((Real.continuous_cos.tendsto 0).comp (scale_zero x))
  have hp := hc.mul hb
  rw [show (1+Real.cos 0)*(x^2/12) = x^2/6 by rw [Real.cos_zero]; ring] at hp
  have hi : Tendsto (fun n : ℕ => (n:ℝ)*(phi (scale x n)).im) atTop (𝓝 0) := by
    have h := ((Real.continuous_sin.tendsto 0).comp (scale_zero x)).mul hb
    rw [Real.sin_zero, zero_mul] at h
    refine h.congr (fun n => ?_)
    simp only [phi, Function.comp_apply]
    ring
  have hu := hp.mul (radial_limit x)
  have hl := hu.sub ((hp.const_mul (4/3)).mul (hi.pow 2))
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hl
  have hboth := (eventually_ge_atTop (3:ℕ)).and
    ((scale_zero x).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hboth] with n h
    have hn : 0 < n := by omega
    exact (local_squeeze (by unfold scale; positivity) (le_of_lt h.2) h.1).1
  · filter_upwards [hboth] with n h
    have hn : 0 < n := by omega
    exact (local_squeeze (by unfold scale; positivity) (le_of_lt h.2) h.1).2

end
end AntiInductiveDice
