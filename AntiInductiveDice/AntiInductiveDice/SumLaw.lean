import AntiInductiveDice.Domination

namespace AntiInductiveDice.Edge
open MeasureTheory Filter Topology Set
noncomputable section

/-- Distribution of the sum of n independent copies (convolution powers). -/
def sumLaw (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n+1 => (sumLaw μ n) ∗ μ

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
instance (n : ℕ) : IsProbabilityMeasure (sumLaw μ n) := by
  induction n with
  | zero => rw [sumLaw]; infer_instance
  | succ n ih => rw [sumLaw]; infer_instance

def gap (μ : Measure ℝ) (n : ℕ) : ℝ :=
  (sumLaw μ n).real (Ioi 0) - (sumLaw μ n).real (Iio 0)

def grid (μ : Measure ℝ) (α : ℝ) := ∀ᵐ x ∂μ, ∃ j : ℤ, x = (j:ℝ) + α
def shift (α : ℝ) (n : ℕ) := Int.fract ((n:ℝ)*α)
theorem shift_mem (α : ℝ) (n : ℕ) : shift α n ∈ Ico (0:ℝ) 1 :=
  ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

/-- Maximal span in lattice units. -/
def maximal (μ : Measure ℝ) :=
  ∀ d : ℝ, 1 < d → ∀ b : ℝ, ¬ (∀ᵐ x ∂μ, ∃ j : ℤ, x = b+d*j)

theorem sum_char (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (t : ℝ) :
    charFun (sumLaw μ n) t = charFun μ t ^ n := by
  induction n with
  | zero => simp [sumLaw,charFun_dirac]
  | succ n ih => rw [sumLaw,charFun_conv,ih,pow_succ]

theorem sum_int (hi : Integrable id μ) (n : ℕ) : Integrable id (sumLaw μ n) := by
  induction n with
  | zero => rw [sumLaw]; exact integrable_dirac (by simp)
  | succ n ih =>
    rw [sumLaw,Measure.conv,integrable_map_measure (by fun_prop) (by fun_prop)]
    exact (ih.comp_fst μ).add (hi.comp_snd _)

omit [IsProbabilityMeasure μ] in
theorem sum_grid {α : ℝ} (hg : grid μ α) (n : ℕ) : grid (sumLaw μ n) (shift α n) := by
  have h (j : ℕ) : grid (sumLaw μ j) ((j:ℝ)*α) := by
    induction j with
    | zero =>
      simp only [grid,sumLaw,ae_dirac_eq]
      exact ⟨0,by simp⟩
    | succ j ih =>
      unfold grid
      rw [sumLaw,Measure.conv,ae_map_iff (by fun_prop)]
      · filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually ih,
          Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hg] with p hp hq
        obtain ⟨a,ha⟩ := hp
        obtain ⟨b,hb⟩ := hq
        refine ⟨a+b,?_⟩
        rw [ha,hb]; push_cast; ring
      · simp only [ofPred_exists]
        exact MeasurableSet.iUnion fun i => measurableSet_singleton _
  filter_upwards [h n] with x hx
  obtain ⟨a,ha⟩ := hx
  refine ⟨a+⌊(n:ℝ)*α⌋,?_⟩
  rw [ha,shift,Int.fract,Int.cast_add]; ring

def wave (t x : ℝ) : ℂ := Complex.exp (↑(t*x)*Complex.I)

theorem wave_int (t : ℝ) : Integrable (wave t) μ := by
  refine (integrable_const (1:ℝ)).mono' (by unfold wave; fun_prop) ?_
  exact Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le

omit [IsProbabilityMeasure μ] in
theorem wave_eq (t : ℝ) : (∫ x, wave t x ∂μ) = charFun μ t := by
  simp [wave,charFun_apply_real,Complex.ofReal_mul]

theorem maximal_strict (hm : maximal μ) : Strict (charFun μ) := by
  intro t ht
  by_contra! h
  have hz : ‖charFun μ t‖ = 1 := le_antisymm (norm_charFun_le_one _) h
  let b := (charFun μ t).arg
  let F := fun x => Complex.exp (↑(t*x-b)*Complex.I)
  let v := Complex.exp (-(b:ℂ)*Complex.I)
  have eq (x : ℝ) : F x = wave t x * v := by
    unfold F wave v
    rw [Complex.ofReal_sub,sub_mul,sub_eq_add_neg,neg_mul,Complex.exp_add]
  have hi : Integrable F μ := by
    rw [funext eq]
    exact (wave_int _).mul_const _
  have hn (x : ℝ) : ‖F x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hint : (∫ x, F x ∂μ) = 1 := by
    rw [funext eq,integral_mul_const,wave_eq]
    have he := Complex.norm_mul_exp_arg_mul_I (charFun μ t)
    rw [hz,Complex.ofReal_one,one_mul] at he
    change charFun μ t * Complex.exp (-(b:ℂ)*Complex.I) = _
    conv_lhs => lhs; rw [← he]
    rw [← Complex.exp_add]
    change Complex.exp ((b:ℂ)*Complex.I + -(b:ℂ)*Complex.I) = _
    rw [neg_mul,add_neg_cancel,Complex.exp_zero]
  have hf : ∀ᵐ x ∂μ, 1 - (F x).re = 0 := by
    have hir : Integrable (fun x => (F x).re) μ := hi.re
    have hnr : 0 ≤ᵐ[μ] (fun x => 1 - (F x).re) := Eventually.of_forall fun x =>
      sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (hn x))
    apply (integral_eq_zero_iff_of_nonneg_ae hnr ((integrable_const _).sub hir)).mp
    rw [integral_sub (integrable_const _) hir]
    have h1 : (∫ x, (F x).re ∂μ) = (∫ x, F x ∂μ).re := integral_re hi
    simp [h1,hint]
  have ht0 := ht.1
  apply hm (2*Real.pi/t) ((lt_div_iff₀ ht0).mpr (by linarith [ht.2,Real.pi_pos])) (b/t)
  filter_upwards [hf] with x hx
  have h1 : (F x).re = 1 := by linarith
  have h2 := Complex.normSq_eq_norm_sq (F x)
  rw [Complex.normSq_apply,hn,h1] at h2
  have he : F x = 1 := Complex.ext h1 (by rw [Complex.one_im]; nlinarith)
  obtain ⟨j,hj⟩ := Complex.exp_eq_one_iff.mp he
  have hi' := congrArg Complex.im hj
  norm_num [Complex.mul_re,Complex.mul_im] at hi'
  refine ⟨j,?_⟩
  field_simp
  nlinarith

end
end AntiInductiveDice.Edge
