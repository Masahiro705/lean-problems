import AntiInductiveDice.Scaling
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

namespace AntiInductiveDice.Edge
open MeasureTheory Filter Topology Asymptotics
noncomputable section

structure Coeff where
  r : ℝ
  a : ℝ
  d : ℝ
  b : ℝ

def Coeff.cumulant (c : Coeff) : Coeff :=
  ⟨c.r, c.a, c.d-c.r^2/2, c.b-c.r*c.a⟩

def mom (μ : Measure ℝ) (j : ℕ) := ∫ x, x^j ∂μ
def raw (μ : Measure ℝ) : Coeff :=
  ⟨-mom μ 2/2,-mom μ 3/6,mom μ 4/24,mom μ 5/120⟩

/-- Index k = 0,1,2 corresponds to moments 3,5,7. -/
def Expansion (ψ : ℝ → ℂ) (c : Coeff) (k : ℕ) : Prop :=
  ∃ U V : ℝ → ℝ, ContinuousWithinAt U (Set.Ioi 0) 0 ∧ ContinuousWithinAt V (Set.Ioi 0) 0 ∧
    (k = 2 ∨ U 0 = 0 ∧ V 0 = 0) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      (ψ t).re = t^2*(c.r + t^2*c.d + t^(2*k)*U t) ∧
      (ψ t).im = t^3*(c.a + t^2*c.b + t^(2*k)*V t)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
private theorem charRemainder {j : ℕ} (hj : MemLp id j μ) (hj' : 0 < j) :
    ∃ w : ℝ → ℂ, ContinuousAt w 0 ∧ w 0 = 0 ∧ ∀ t : ℝ,
      charFun μ t = (∑ i ∈ Finset.range (j+1), (i.factorial : ℂ)⁻¹ *
        ((t:ℂ)*Complex.I)^i * (mom μ i : ℂ)) + w t * (t:ℂ)^j := by
  let P := taylorWithinEval (charFun μ) j Set.univ 0
  have h : (fun t => charFun μ t - P t) =o[𝓝 0] (fun t => (t:ℂ)^j) := by
    have h0 := taylor_isLittleO_univ (x₀ := 0) (contDiff_charFun hj)
    apply IsLittleO.of_bound
    intro c hc
    simpa [P, norm_pow, Complex.norm_real] using h0.def hc
  let w := fun t : ℝ => (charFun μ t - P t) / (t:ℂ)^j
  have hw : w 0 = 0 := by simp [w,zero_pow hj'.ne']
  refine ⟨w,?_,hw,?_⟩
  · unfold ContinuousAt; rw [hw]; exact h.tendsto_div_nhds_zero
  intro t
  have he : P t = _ := taylorWithinEval_charFun_zero hj t
  have he' : P t = ∑ i ∈ Finset.range (j+1), (i.factorial : ℂ)⁻¹ *
        ((t:ℂ)*Complex.I)^i * (mom μ i : ℂ) := by
    rw [he]
    rfl
  rw [← he']
  by_cases ht : t = 0
  · subst t
    have hh := h.def (by norm_num : (0:ℝ) < 1)
    have hh' := mem_of_mem_nhds hh
    simp [zero_pow hj'.ne',sub_eq_zero] at hh'
    simp [hw,hh']
  · unfold w
    rw [div_mul_cancel₀ _ (by exact pow_ne_zero _ (by exact_mod_cast ht))]
    ring

set_option maxHeartbeats 1800000 in
theorem char_expansion {k : ℕ} (hk : k ≤ 2) (hm : mom μ 1 = 0)
    (hint : MemLp id ((2*k+3 : ℕ) : ENNReal) μ) :
    Expansion (fun t => charFun μ t - 1) (raw μ) k := by
  obtain ⟨w,hw,hw0,he⟩ := charRemainder hint (by omega)
  have hm0 : mom μ 0 = 1 := by simp [mom]
  have hR : ContinuousAt (fun t => (w t).re) 0 := Complex.continuous_re.continuousAt.comp hw
  have hI : ContinuousAt (fun t => (w t).im) 0 := Complex.continuous_im.continuousAt.comp hw
  interval_cases k
  · refine ⟨fun t => t*(w t).re-t^2*(raw μ).d,fun t => (w t).im-t^2*(raw μ).b,
      by fun_prop,by fun_prop,Or.inr (by simp [hw0]),?_⟩
    filter_upwards with t
    rw [he]
    norm_num [Finset.sum_range_succ, Nat.factorial,hm,hm0,raw,
      mul_pow,Complex.mul_re,Complex.mul_im,← Complex.ofReal_pow]
    constructor <;> ring
  · refine ⟨fun t => t*(w t).re,fun t => (w t).im,by fun_prop,hI.continuousWithinAt,
      Or.inr (by simp [hw0]),?_⟩
    filter_upwards with t
    rw [he]
    norm_num [Finset.sum_range_succ,Nat.factorial,hm,hm0,raw,
      mul_pow,Complex.mul_re,Complex.mul_im,← Complex.ofReal_pow]
    constructor <;> ring
  · refine ⟨fun t => -mom μ 6/720 + t*(w t).re,fun t => -mom μ 7/5040+(w t).im,
      by fun_prop,by fun_prop,Or.inl rfl,?_⟩
    filter_upwards with t
    rw [he]
    norm_num [Finset.sum_range_succ,Nat.factorial,hm,hm0,raw,
      mul_pow,Complex.mul_re,Complex.mul_im,← Complex.ofReal_pow]
    constructor <;> ring

end
end AntiInductiveDice.Edge
