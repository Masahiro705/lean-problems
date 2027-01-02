import AntiInductiveDice.General
import AntiInductiveDice.Moments
namespace AntiInductiveDice
open MeasureTheory Filter Topology Set Edge
noncomputable section

def diceLaw : Measure ℝ :=
  Measure.map (fun r : Round => (roundDelta r : ℝ))
    ((36:ENNReal)⁻¹ • Measure.count)

instance : IsProbabilityMeasure diceLaw := by
  constructor
  rw [diceLaw,Measure.map_apply (measurable_of_finite _) MeasurableSet.univ,
    preimage_univ, smul_apply,smul_eq_mul,Measure.count_univ]
  norm_num [ENat.card_eq_coe_fintype_card,Round]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

theorem dice_moment (k : ℕ) : mom diceLaw k = (momentSum k : ℝ)/36 := by
  unfold mom diceLaw
  rw [integral_map (measurable_of_finite _).aemeasurable (by fun_prop), integral_smul_measure,
    integral_count,ENNReal.toReal_inv,ENNReal.toReal_ofNat,smul_eq_mul]
  unfold momentSum
  rw [Fintype.sum_prod_type]
  push_cast
  ring

theorem dice_seven : MemLp id 7 diceLaw := by
  apply MemLp.of_bound (by fun_prop) 6
  unfold diceLaw
  rw [ae_map_iff (measurable_of_finite _).aemeasurable (by exact measurableSet_le (by fun_prop) (by fun_prop))]
  refine Eventually.of_forall fun r => ?_
  simp only [id_eq,Real.norm_eq_abs,roundDelta]
  have h : (step r:ℝ) ≤ 12 := by exact_mod_cast step_le r
  push_cast
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (step r)],by linarith⟩

theorem dice_char : charFun diceLaw = phi := by
  funext t
  rw [← wave_eq,diceLaw,integral_map (measurable_of_finite _).aemeasurable
    (by unfold wave; fun_prop),integral_smul_measure,integral_count,
    ENNReal.toReal_inv,ENNReal.toReal_ofNat,Complex.real_smul]
  have he (r : Round) : wave t (roundDelta r) = phase (roundDelta r) t := by
    unfold wave phase
    rw [mul_comm t]
  simp_rw [he]
  rw [characteristic]
  push_cast
  ring

theorem dice_strict : Strict phi := by
  intro t ht
  by_cases h : t ≤ 1/2
  · have ht' := ht.1
    exact (local_bounds ht'.le h).2.2.2.2.trans_lt
      (Real.exp_lt_one_iff.mpr (by nlinarith))
  · exact (far_bounds (le_of_not_ge h) ht.2).trans_lt (by norm_num)

theorem dice_coeff : coeff diceLaw = ⟨-(61/12),1/12,-385/96,31/72⟩ := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := five_moments
  norm_num [coeff,raw,Coeff.cumulant,dice_moment,h2,h3,h4,h5]

def C₀ := 1 / (6 * Real.sqrt (2*Real.pi) * (61/6:ℝ)^((3:ℝ)/2))
def C₁ := (1666737/1815848)*C₀

theorem dice_constants : lead (coeff diceLaw) 0 = C₀ ∧ nextTerm (coeff diceLaw) 0 = C₁ := by
  have h1 : lead (coeff diceLaw) 0 = C₀ := by
    rw [dice_coeff]
    unfold lead C₀ saw eps
    dsimp
    rw [ite_eq_left (rfl : (0:ℝ)=0),show (-2:ℝ) * -(61/12)=61/6 by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),
      show (3:ℝ)/2 = 1+1/2 by norm_num, Real.rpow_add (by norm_num : (0:ℝ)<61/6),
      Real.rpow_one,← Real.sqrt_eq_rpow]
    ring
  refine ⟨h1,?_⟩
  rw [C₁,← h1,dice_coeff]
  unfold nextTerm lead q ltwo lthree saw eps
  simp only [ite_true]
  ring

private theorem dice_inversion (n : ℕ) :
    (∫ t in (0:ℝ)..Real.pi, kernelF phi n 0 t) =
      Real.pi*((probB n : ℝ)-(probA n : ℝ)) := by
  have h : (∫ t in (0:ℝ)..Real.pi, kernelF phi n 0 t) = ∫ t in (0:ℝ)..Real.pi, H n t := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le,integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    rw [H_weight ht.1 ht.2]
    simp [kernelF,realWeight,imagWeight]
  rw [h,H_integral,difference_eq_wins]
  unfold probB probA
  push_cast
  ring

private theorem dice_order {k : ℕ} (hk : k ≤ 2) :
    let R := fun n : ℕ => (n:ℝ)^k * (Real.sqrt n*((probB n:ℝ)-(probA n:ℝ)) -
      (C₀+C₁/n))
    (∃ C : ℝ, ∀ᶠ n in atTop, |R n| ≤ C) ∧ (k = 2 ∨ Tendsto R atTop (𝓝 0)) := by
  have hm : mom diceLaw 1 = 0 := by rw [dice_moment,five_moments.1]; norm_num
  have hint : MemLp id ((2*k+3:ℕ):ENNReal) diceLaw :=
    dice_seven.mono_exponent (by exact_mod_cast (by omega : 2*k+3 ≤ 7))
  have hex := Expansion.log hk (char_expansion hk hm hint)
  rw [dice_char] at hex
  have hc : (coeff diceLaw).r < 0 := by rw [dice_coeff]; norm_num
  have hψ : Continuous phi := dice_char ▸ (continuous_charFun (μ := diceLaw))
  have h0 : phi 0 = 1 := by rw [← dice_char]; simp [charFun_zero]
  have h := fourier_asymptotics hk hc hψ h0 dice_strict hex
    (u := fun _ => 0) (fun _ => ⟨le_rfl,zero_lt_one⟩)
    (Δ := fun n => (probB n:ℝ)-(probA n:ℝ)) (fun n _ => dice_inversion n)
  simpa only [approxGap,dice_constants.1,dice_constants.2] using h

theorem win_gap_second_limit :
    Tendsto (fun n : ℕ => (n:ℝ)*(Real.sqrt n*((probB n:ℝ)-(probA n:ℝ)) - C₀))
      atTop (𝓝 C₁) := by
  have h := (dice_order (k := 1) (by decide)).2.resolve_left (by decide)
  have hh := h.add_const C₁
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp
  ring

theorem win_gap_two_terms :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      |Real.sqrt n*((probB n:ℝ)-(probA n:ℝ)) - (C₀+C₁/n)| ≤ C/(n:ℝ)^2 := by
  obtain ⟨C,h⟩ := (dice_order (k := 2) le_rfl).1
  refine ⟨C,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n he hn
  rw [abs_mul,abs_of_nonneg (sq_nonneg (n:ℝ))] at he
  rwa [le_div_iff₀ (by positivity : 0 < (n:ℝ)^2),mul_comm]

/-- The unscaled win gap with an O(n^(-5/2)) error. -/
theorem win_gap_remainder :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |((probB n:ℝ)-(probA n:ℝ)) -
        (C₀/Real.sqrt n + C₁/((n:ℝ)*Real.sqrt n))| ≤ C/((n:ℝ)^2*Real.sqrt n) := by
  obtain ⟨C,hC⟩ := win_gap_two_terms
  refine ⟨|C|+1,by positivity,?_⟩
  filter_upwards [hC,eventually_gt_atTop 0] with n he hn
  have hs : 0 < Real.sqrt (n:ℝ) := by positivity
  have h' := div_le_div_of_nonneg_right he hs.le
  have hd : |(Real.sqrt n * ((probB n:ℝ)-(probA n:ℝ)) - (C₀+C₁/n))/Real.sqrt n| ≤ C/((n:ℝ)^2*Real.sqrt n) := by
    rw [abs_div,abs_of_pos hs,← div_div]
    exact h'
  have heq : (Real.sqrt n * ((probB n:ℝ)-(probA n:ℝ)) - (C₀+C₁/n))/Real.sqrt n =
      ((probB n:ℝ)-(probA n:ℝ)) - (C₀/Real.sqrt n + C₁/((n:ℝ)*Real.sqrt n)) := by
    field_simp
  rw [heq] at hd
  exact hd.trans (div_le_div_of_nonneg_right (by linarith [le_abs_self C]) (by positivity))

end
end AntiInductiveDice
