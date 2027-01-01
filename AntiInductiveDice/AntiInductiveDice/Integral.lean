import AntiInductiveDice.Tail
namespace AntiInductiveDice
open MeasureTheory intervalIntegral
open scoped Nat
noncomputable section

theorem main_integral {n : ℕ} (hn : 32 ≤ n) :
    1/(2700*Real.sqrt n) ≤ ∫ t in (0:ℝ)..(1/2), M n t := by
  let s := Real.sqrt (n:ℝ)
  let T := 1/(3*s)
  have hn' : (32:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs2 : s^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  have hs1 : 1 ≤ s := by nlinarith
  have hT : 0 ≤ T := by positivity
  have hT' : T ≤ 1/2 := by
    dsimp [T]
    apply (div_le_iff₀ (show 0 < 3*s by positivity)).mpr
    linarith
  have hM := (M_cont n)
  have hm : (∫ t in (0:ℝ)..T, M n t) ≤ ∫ t in (0:ℝ)..(1/2), M n t := by
    have h := intervalIntegral.integral_nonneg_of_forall (μ := volume) hT' (f := M n) (by intro t; unfold M; positivity)
    linarith [intervalIntegral.integral_add_adjacent_intervals (hM.intervalIntegrable (μ := volume) 0 T) (hM.intervalIntegrable T (1/2))]
  have hpoly : (∫ t in (0:ℝ)..T, (n:ℝ)/20*t^2*(1-6*(n:ℝ)*t^2)) ≤ ∫ t in (0:ℝ)..T, M n t := by
    apply intervalIntegral.integral_mono_on hT ((by fun_prop : Continuous fun t : ℝ => (n:ℝ)/20*t^2*(1-6*(n:ℝ)*t^2)).intervalIntegrable 0 T) (hM.intervalIntegrable 0 T)
    intro t _
    unfold M
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have he : (∫ t in (0:ℝ)..T, (n:ℝ)/20*t^2*(1-6*(n:ℝ)*t^2)) = 1/(2700*s) := by
    calc
      _ = ∫ t in (0:ℝ)..T, (n:ℝ)/20*t^2 - (3*(n:ℝ)^2/10)*t^4 := by
        apply intervalIntegral.integral_congr
        intro t _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun t : ℝ => (n:ℝ)/20*t^2).intervalIntegrable 0 T)
          ((by fun_prop : Continuous fun t : ℝ => (3*(n:ℝ)^2/10)*t^4).intervalIntegrable 0 T)]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow, integral_pow]
        norm_num
        dsimp [T]
        rw [← hs2]
        field_simp
        <;> ring
  rw [he] at hpoly
  exact hpoly.trans hm

private theorem gauss8 (a : ℝ) (ha : 0 < a) :
    (∫ t in Set.Ioi (0:ℝ), t^8*Real.exp (-a*t^2)) =
      105/32*Real.sqrt Real.pi/(a^4*Real.sqrt a) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := (2:ℝ)) (q := (8:ℝ)) (b := a) (by norm_num) (by norm_num) ha
  have h8 : Real.Gamma (9/2) = 105/16*Real.sqrt Real.pi := by
    have h' := Real.Gamma_nat_add_half 4
    norm_num [Nat.doubleFactorial] at h'
    convert h' using 1 <;> ring
  norm_num [Real.rpow_natCast] at h
  -- normalize the real exponent to four plus one half
  have hr : a^(-(9/2):ℝ) = (a^4*Real.sqrt a)⁻¹ := by
    rw [Real.rpow_neg ha.le, show (9/2:ℝ) = 4 + 1/2 by norm_num, Real.rpow_add ha, ← Real.sqrt_eq_rpow]
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  -- the preceding normalization is purely rational, so the gamma identity suffices
  rw [h8, hr] at h
  rw [show (∫ t in Set.Ioi (0:ℝ), t^8*Real.exp (-a*t^2)) =
    (∫ t in Set.Ioi (0:ℝ), t^8*Real.exp (-(a*t^2))) by simp only [neg_mul], h]
  ring

theorem error_integral {n : ℕ} (hn : 32 ≤ n) :
    (∫ t in (0:ℝ)..(1/2), E n t) ≤ 16/2187 / ((n:ℝ)*Real.sqrt n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let a : ℝ := 2*n
  let f : ℝ → ℝ := fun t => t^8*Real.exp (-a*t^2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hf : IntegrableOn f (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq ha (s := (8:ℝ)) (by norm_num)
    simpa [f, Real.rpow_natCast] using h
  have hle : (∫ t in (0:ℝ)..(1/2), f t) ≤ ∫ t in Set.Ioi (0:ℝ), f t := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
    exact setIntegral_mono_set hf (Filter.Eventually.of_forall (by intro t; positivity)) (Filter.Eventually.of_forall (fun t ht => ht.1))
  have hG := gauss8 a ha
  have hG' : (∫ t in Set.Ioi (0:ℝ), f t) ≤ 1/((n:ℝ)^4*Real.sqrt n) := by
    change (∫ t in Set.Ioi (0:ℝ), t^8*Real.exp (-a*t^2)) ≤ _
    rw [hG]
    have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hn'
    have hs' : Real.sqrt (n:ℝ) ≤ Real.sqrt a := by
      apply Real.sqrt_le_sqrt
      dsimp [a]; linarith
    have hpi : Real.sqrt Real.pi ≤ 2 := by
      have h := Real.sq_sqrt Real.pi_pos.le
      nlinarith [Real.sqrt_nonneg Real.pi, Real.pi_lt_four]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h₁ := mul_le_mul_of_nonneg_right hpi (show 0 ≤ (n:ℝ)^4*Real.sqrt n by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hs' (show 0 ≤ (n:ℝ)^4 by positivity)
    dsimp [a]
    nlinarith only [h₁,h₂,show 0 ≤ (n:ℝ)^4*Real.sqrt n by positivity]
  unfold E
  have heq : (∫ t in (0:ℝ)..(1/2), 16/2187*(n:ℝ)^3*t^8*Real.exp (-2*(n:ℝ)*t^2)) =
      (16/2187*(n:ℝ)^3)*(∫ t in (0:ℝ)..(1/2), f t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    unfold f a
    ring
  rw [heq]
  have h := mul_le_mul_of_nonneg_left (hle.trans hG') (show 0 ≤ 16/2187*(n:ℝ)^3 by positivity)
  refine h.trans_eq ?_
  have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hn'
  field_simp

theorem combined_integral {n : ℕ} (hn : 32 ≤ n) :
    1/(2700*Real.sqrt n) - 16/2187 / ((n:ℝ)*Real.sqrt n) - 32*(1/2:ℝ)^n
      ≤ ∫ t in (0:ℝ)..Real.pi, H n t := by
  have hp : (1/2:ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hI := H_cont n
  have hloc : (∫ t in (0:ℝ)..(1/2), M n t - E n t) ≤ ∫ t in (0:ℝ)..(1/2), H n t := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
      (((M_cont n).sub (E_cont n)).intervalIntegrable _ _) (hI.intervalIntegrable _ _)
    intro t ht
    exact local_H hn ht.1 ht.2.le
  rw [intervalIntegral.integral_sub ((M_cont n).intervalIntegrable _ _) ((E_cont n).intervalIntegrable _ _)] at hloc
  have hfar : (∫ _t in (1/2:ℝ)..Real.pi, -8*(1/2:ℝ)^n) ≤ ∫ t in (1/2:ℝ)..Real.pi, H n t := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hp
      ((continuous_const.intervalIntegrable (μ := volume) _ _)) (hI.intervalIntegrable _ _)
    intro t ht
    exact far_H ht.1 ht.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hfar
  have hπ : (Real.pi-1/2)*(-8*(1/2:ℝ)^n) ≥ -32*(1/2:ℝ)^n := by
    nlinarith [mul_nonneg (show 0 ≤ 4-(Real.pi-1/2) by linarith [Real.pi_lt_four]) (show 0 ≤ (1/2:ℝ)^n by positivity)]
  have h := intervalIntegral.integral_add_adjacent_intervals (hI.intervalIntegrable (μ := volume) 0 (1/2)) (hI.intervalIntegrable (1/2) Real.pi)
  linarith [main_integral hn, error_integral hn]

private theorem tail_scaled (n : ℕ) (hn : 32 ≤ n) :
    Real.sqrt n * (1/2:ℝ)^n ≤ 6*(1/2:ℝ)^32 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : Real.sqrt (32:ℝ) ≤ 6 := by nlinarith [Real.sq_sqrt (show 0 ≤ (32:ℝ) by norm_num), Real.sqrt_nonneg (32:ℝ)]
    norm_cast at *
    exact mul_le_mul_of_nonneg_right h (by positivity)
  | succ n hn ih =>
    have h : Real.sqrt ((n+1:ℕ):ℝ) ≤ 2*Real.sqrt (n:ℝ) := by
      have hs := Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)
      have hs' := Real.sq_sqrt (show 0 ≤ ((n+1:ℕ):ℝ) by positivity)
      have hn' : (32:ℝ) ≤ n := by exact_mod_cast hn
      push_cast at hs' ⊢
      nlinarith [Real.sqrt_nonneg (n:ℝ), Real.sqrt_nonneg ((n:ℝ)+1)]
    calc
      _ ≤ (2*Real.sqrt (n:ℝ))*(1/2:ℝ)^(n+1) :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = Real.sqrt (n:ℝ)*(1/2:ℝ)^n := by rw [pow_succ]; ring
      _ ≤ _ := ih

theorem large (n : ℕ) (hn : 32 ≤ n) : 0 < difference n := by
  have hn' : (32:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hb := combined_integral hn
  have ht := tail_scaled n hn
  have hrat : 16/2187 / (n:ℝ) ≤ 16/2187/32 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn'
  have hpositive : 0 < Real.sqrt n *
      (1/(2700*Real.sqrt n) - 16/2187 / ((n:ℝ)*Real.sqrt n) - 32*(1/2:ℝ)^n) := by
    rw [show Real.sqrt n *
      (1/(2700*Real.sqrt n) - 16/2187 / ((n:ℝ)*Real.sqrt n) - 32*(1/2:ℝ)^n) =
      1/2700 - 16/2187/(n:ℝ) - 32*(Real.sqrt n*(1/2:ℝ)^n) by field_simp]
    nlinarith only [ht, hrat]
  have hpositive' := (mul_pos_iff_of_pos_left hs).mp hpositive
  have hi : 0 < ∫ t in (0:ℝ)..Real.pi, H n t := hpositive'.trans_le hb
  rw [H_integral] at hi
  have hdiff := (div_pos_iff_of_pos_right (show 0 < (36:ℝ)^n by positivity)).mp hi
  have : 0 < (difference n : ℝ) := (mul_pos_iff_of_pos_left Real.pi_pos).mp hdiff
  exact_mod_cast this

end
end AntiInductiveDice
