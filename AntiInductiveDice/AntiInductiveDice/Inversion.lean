import AntiInductiveDice.SumLaw
namespace AntiInductiveDice.Edge
open MeasureTheory Filter Topology Set
noncomputable section

def osc (u x t : ℝ) :=
  eps u * Real.cos ((x-u)*t) + weight t * Real.sin ((x-u)*t)

private theorem osc_eq (u x t : ℝ) :
    osc u x t = realWeight u t * (wave t x).re + imagWeight u t * (wave t x).im := by
  unfold osc realWeight imagWeight eps wave
  rw [Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,sub_mul,
    Real.sin_sub,Real.cos_sub,mul_comm t x]
  ring

private theorem osc_bound (u x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    |osc u x t| ≤ 1 + 4*|x-u| := by
  obtain ⟨hw,hw'⟩ := weight_bounds ht.1 ht.2
  have he : |eps u| ≤ 1 := by unfold eps; split <;> norm_num
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    simpa using mul_le_mul he (Real.abs_cos_le_one ((x-u)*t)) (abs_nonneg _) zero_le_one
  rw [abs_mul,abs_of_nonneg hw]
  have ht' := ht.1
  refine (mul_le_mul hw' Real.abs_sin_le_abs (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [abs_mul,abs_of_pos ht']
  field_simp

private theorem osc_sign {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) {x : ℝ}
    (hx : ∃ j : ℤ, x = (j:ℝ)+u) :
    (∫ t in Ioo 0 Real.pi, osc u x t) = Real.pi *
      ((Ioi (0:ℝ)).indicator (1 : ℝ → ℝ) x - (Iio (0:ℝ)).indicator (1 : ℝ → ℝ) x) := by
  obtain ⟨j,rfl⟩ := hx
  have hi : (∫ t in Ioo 0 Real.pi, osc u ((j:ℝ)+u) t) =
      ∫ t in Ioo 0 Real.pi, shiftedKernel u j t := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    rw [shifted_identity u j ht.1 ht.2,osc_eq,wave,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im,mul_comm t]
  rw [hi,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le Real.pi_pos.le,
    shifted_integral hu.1 hu.2]
  simp only [indicator,mem_Ioi,mem_Iio,Pi.one_apply]
  split_ifs <;> linarith

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
private theorem osc_int (hi : Integrable id μ) (u : ℝ) :
    Integrable (Function.uncurry (osc u)) (μ.prod (volume.restrict (Ioo 0 Real.pi))) := by
  have h : Integrable (fun x => 1+4*|x-u|) μ :=
    (integrable_const _).add ((hi.sub (integrable_const u)).abs.const_mul _)
  refine (h.comp_fst _).mono' ?_ ?_
  · unfold Function.uncurry osc weight
    fun_prop
  filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
    (ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := Real.pi)))] with p hp
  rw [Real.norm_eq_abs]
  exact osc_bound u p.1 hp

private theorem osc_char (μ : Measure ℝ) [IsProbabilityMeasure μ] (u t : ℝ) :
    (∫ x, osc u x t ∂μ) = realWeight u t * (charFun μ t).re +
      imagWeight u t * (charFun μ t).im := by
  have h := wave_int (μ := μ) t
  have hr : Integrable (fun x => (wave t x).re) μ := h.re
  have hi : Integrable (fun x => (wave t x).im) μ := h.im
  have h1 : (∫ x, (wave t x).re ∂μ) = (∫ x, wave t x ∂μ).re := integral_re h
  have h2 : (∫ x, (wave t x).im ∂μ) = (∫ x, wave t x ∂μ).im := integral_im h
  simp_rw [osc_eq]
  rw [integral_add (hr.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul,
    h1,h2,wave_eq]

/-- Exact sign inversion, including infinite supports and moving lattices. -/
theorem inversion {α : ℝ} (hg : grid μ α) (hi : Integrable id μ) (n : ℕ) :
    (∫ t in (0:ℝ)..Real.pi, kernelF (charFun μ) n (shift α n) t) = Real.pi*gap μ n := by
  let ν := sumLaw μ n
  let u := shift α n
  have h (t : ℝ) : kernelF (charFun μ) n u t = ∫ x, osc u x t ∂ν := by
    rw [osc_char]; unfold ν kernelF; rw [sum_char]
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,integral_Ioc_eq_integral_Ioo,
    show kernelF (charFun μ) n (shift α n) = _ from funext h,
    ← integral_integral_swap (osc_int (sum_int hi n) u)]
  have he := integral_congr_ae (μ := ν) ((sum_grid hg n).mono fun x hx =>
    osc_sign (shift_mem α n) hx)
  rw [he, integral_const_mul, integral_sub, integral_indicator_one measurableSet_Ioi,
    integral_indicator_one measurableSet_Iio]
  · rfl
  · exact (integrable_const _).indicator measurableSet_Ioi
  · exact (integrable_const _).indicator measurableSet_Iio

end
end AntiInductiveDice.Edge
