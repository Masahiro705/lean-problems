import AntiInductiveDice.Period
namespace AntiInductiveDice.Edge
open MeasureTheory Filter Topology Set
noncomputable section

/-- A lattice of maximal span h, with no restriction on its translate λ. -/
structure Lattice (μ : Measure ℝ) (a h : ℝ) : Prop where
  pos : 0 < h
  support : ∀ᵐ x ∂μ, ∃ j : ℤ, x = a+h*j
  max : ∀ d : ℝ, h < d → ∀ b : ℝ, ¬ (∀ᵐ x ∂μ, ∃ j : ℤ, x = b+d*j)

def units (μ : Measure ℝ) (h : ℝ) := μ.map (fun x => x/h)
variable {μ : Measure ℝ} {a h : ℝ}

theorem Lattice.normal (hl : Lattice μ a h) :
    grid (units μ h) (a/h) ∧ maximal (units μ h) := by
  have hh := hl.pos
  constructor
  · unfold grid units
    rw [ae_map_iff (by fun_prop)]
    · filter_upwards [hl.support] with x hx
      obtain ⟨j,rfl⟩ := hx
      exact ⟨j,by field_simp; ring⟩
    · simp only [ofPred_exists]
      exact MeasurableSet.iUnion fun j => measurableSet_singleton _
  intro d hd b hb
  apply hl.max (h*d) (by nlinarith) (h*b)
  unfold units at hb
  rw [ae_map_iff (by fun_prop)] at hb
  · filter_upwards [hb] with x hx
    obtain ⟨j,hj⟩ := hx
    exact ⟨j,by rw [(div_eq_iff hh.ne').mp hj]; ring⟩
  · simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun j => measurableSet_singleton _

theorem units_mom (μ : Measure ℝ) (h : ℝ) (j : ℕ) :
    mom (units μ h) j = mom μ j / h^j := by
  unfold mom units
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp_rw [div_pow,integral_div]

theorem units_mem {p : ENNReal} (hi : MemLp id p μ) (h : ℝ) : MemLp id p (units μ h) := by
  unfold units
  rw [memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def,div_eq_mul_inv] using hi.mul_const h⁻¹

variable [IsProbabilityMeasure μ]

instance (h : ℝ) : IsProbabilityMeasure (units μ h) := by
  constructor
  rw [units,Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,measure_univ]

theorem units_sum (h : ℝ) (n : ℕ) : sumLaw (units μ h) n = units (sumLaw μ n) h := by
  induction n with
  | zero => rw [sumLaw,sumLaw,units,Measure.map_dirac,zero_div]
  | succ n ih =>
    rw [sumLaw,sumLaw,ih]
    let L : ℝ →+ ℝ := ⟨⟨fun x => x/h,zero_div h⟩,fun x y => add_div x y h⟩
    have hm : Measurable L := by change Measurable (fun x : ℝ => x/h); fun_prop
    exact (Measure.map_conv_addMonoidHom L hm).symm

theorem units_gap (hh : 0 < h) (n : ℕ) : gap (units μ h) n = gap μ n := by
  have hp : (fun x : ℝ => x/h) ⁻¹' Ioi 0 = Ioi 0 :=
    Set.ext fun _ => div_pos_iff_of_pos_right hh
  have hn : (fun x : ℝ => x/h) ⁻¹' Iio 0 = Iio 0 :=
    Set.ext fun _ => by simp [div_lt_iff₀ hh]
  rw [gap, gap, units_sum, units]
  have hf : Measurable (fun x : ℝ => x/h) := by fun_prop
  simp only [Measure.real_def,Measure.map_apply hf measurableSet_Ioi,
    Measure.map_apply hf measurableSet_Iio,hp,hn]

variable (hl : Lattice μ a h) (hm : mom μ 1 = 0) (hv : 0 < mom μ 2)
include hl hm hv

omit [IsProbabilityMeasure μ] in
private theorem normalized_moments : mom (units μ h) 1 = 0 ∧ 0 < mom (units μ h) 2 := by
  rw [units_mom,units_mom,hm,zero_div]
  have := hl.pos
  exact ⟨rfl,by positivity⟩

theorem Lattice.convergence (hint : MemLp id 3 μ) :
    (∃ L : ℝ, Tendsto (fun n : ℕ => Real.sqrt n*gap μ n) atTop (𝓝 L)) ↔
      ∃ j : ℤ, (j:ℝ) = 2*a/h := by
  obtain ⟨h1,h2⟩ := normalized_moments hl hm hv
  have he := convergence_iff hl.normal.1 hl.normal.2 h1 h2 (units_mem hint h)
  simpa only [units_gap hl.pos, mul_div_assoc] using he

theorem Lattice.leading (hint : MemLp id 3 μ) :
    Tendsto (fun n : ℕ => Real.sqrt n * gap μ n -
      (h*saw (shift (a/h) n) - mom μ 3/(3*mom μ 2))/Real.sqrt (2*Real.pi*mom μ 2))
      atTop (𝓝 0) := by
  obtain ⟨h1,h2⟩ := normalized_moments hl hm hv
  have he := third_order hl.normal.1 hl.normal.2 h1 h2 (units_mem hint h)
  refine he.congr fun n => ?_
  rw [units_gap hl.pos,lead_eq,units_mom,units_mom,
    ← mul_div_assoc (2*Real.pi),Real.sqrt_div (by positivity),Real.sqrt_sq hl.pos.le]
  have := hl.pos
  field_simp

theorem Lattice.second (hint : MemLp id 5 μ) :
    Tendsto (fun n : ℕ => (n:ℝ)*(Real.sqrt n*gap μ n -
        lead (coeff (units μ h)) (shift (a/h) n)) -
      nextTerm (coeff (units μ h)) (shift (a/h) n)) atTop (𝓝 0) := by
  obtain ⟨h1,h2⟩ := normalized_moments hl hm hv
  simpa only [units_gap hl.pos] using fifth_order hl.normal.1 hl.normal.2 h1 h2 (units_mem hint h)

theorem Lattice.two_terms (hint : MemLp id 7 μ) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |Real.sqrt n * gap μ n -
      approxGap (coeff (units μ h)) n (shift (a/h) n)| ≤ C/(n:ℝ)^2 := by
  obtain ⟨h1,h2⟩ := normalized_moments hl hm hv
  obtain ⟨C,hC⟩ := seventh_order hl.normal.1 hl.normal.2 h1 h2 (units_mem hint h)
  refine ⟨C,?_⟩
  filter_upwards [hC,eventually_gt_atTop 0] with n he hn
  rw [units_gap hl.pos,abs_mul,abs_of_nonneg (sq_nonneg (n:ℝ))] at he
  rwa [approxGap,le_div_iff₀ (by positivity : 0 < (n:ℝ)^2),mul_comm]

end
end AntiInductiveDice.Edge
