import AntiInductiveDice.General
namespace AntiInductiveDice.Edge
open MeasureTheory Filter Topology Set
noncomputable section

/-- The sawtooth differs from -2 n α by an integer, even at ties. -/
private theorem shift_int (α : ℝ) (n : ℕ) :
    ∃ j : ℤ, saw (shift α n) = (j:ℝ) - 2*n*α := by
  by_cases h : shift α n = 0
  · refine ⟨2*⌊(n:ℝ)*α⌋,?_⟩
    unfold saw eps
    rw [ite_eq_left h]
    unfold shift Int.fract
    push_cast
    ring
  refine ⟨1+2*⌊(n:ℝ)*α⌋,?_⟩
  unfold saw eps
  rw [ite_eq_right h]
  unfold shift Int.fract
  push_cast
  ring

theorem saw_zero {α : ℝ} (h : ∃ j : ℤ, (j:ℝ) = 2*α) (n : ℕ) :
    saw (shift α n) = 0 := by
  obtain ⟨j,hj⟩ := h
  let m : ℤ := n*j - 2*⌊(n:ℝ)*α⌋
  have hm : (m:ℝ) = 2*shift α n := by
    unfold m shift Int.fract
    push_cast
    rw [hj]
    ring
  obtain ⟨h0,h1⟩ := shift_mem α n
  have hm0 : (0:ℤ) ≤ m := by exact_mod_cast (show (0:ℝ) ≤ m by linarith)
  have hm2 : m < 2 := by exact_mod_cast (show (m:ℝ) < 2 by linarith)
  have : m = 0 ∨ m = 1 := by omega
  unfold saw eps
  rcases this with he|he <;> rw [he] at hm <;> norm_num at hm
  · rw [ite_eq_left (show shift α n = 0 by linarith)]; linarith
  rw [ite_eq_right (show shift α n ≠ 0 by linarith)]; linarith

theorem saw_criterion (α : ℝ) :
    (∃ y : ℝ, Tendsto (fun n => saw (shift α n)) atTop (𝓝 y)) ↔
      ∃ j : ℤ, (j:ℝ) = 2*α := by
  constructor
  · rintro ⟨y,hy⟩
    have ht := ((hy.comp (tendsto_add_atTop_nat 1)).sub hy).add_const (2*α)
    rw [sub_self,zero_add] at ht
    apply Real.isClosed_range_intCast.mem_of_tendsto ht
    refine Eventually.of_forall fun n => ?_
    obtain ⟨a,ha⟩ := shift_int α (n+1)
    obtain ⟨b,hb⟩ := shift_int α n
    refine ⟨a-b,?_⟩
    simp only [Function.comp_apply,ha,hb]
    push_cast
    ring
  · intro hj
    refine ⟨0,?_⟩
    simp only [saw_zero hj]
    exact tendsto_const_nhds

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}

theorem lead_eq (μ : Measure ℝ) (u : ℝ) :
    lead (coeff μ) u = (saw u - mom μ 3/(3*mom μ 2)) / Real.sqrt (2*Real.pi*mom μ 2) := by
  unfold lead coeff Coeff.cumulant raw
  dsimp
  rw [show -2*(-mom μ 2/2) = mom μ 2 by ring]
  ring

theorem convergence_iff (hg : grid μ α) (hs : maximal μ)
    (hm : mom μ 1 = 0) (hv : 0 < mom μ 2) (hint : MemLp id 3 μ) :
    (∃ L : ℝ, Tendsto (fun n : ℕ => Real.sqrt n*gap μ n) atTop (𝓝 L)) ↔
      ∃ j : ℤ, (j:ℝ) = 2*α := by
  have h := third_order hg hs hm hv hint
  simp_rw [lead_eq] at h
  rw [← saw_criterion]
  let D := Real.sqrt (2*Real.pi*mom μ 2)
  let M := mom μ 3/(3*mom μ 2)
  have hd : 0 < D := by unfold D; positivity
  constructor
  · rintro ⟨L,hL⟩
    refine ⟨_,(((hL.sub h).mul_const D).add_const M).congr fun n => ?_⟩
    change (_ - (_ - (saw (shift α n) - M)/D))*D + M = _
    field_simp
    ring
  rintro ⟨y,hy⟩
  refine ⟨_,(h.add ((hy.sub_const M).div_const D)).congr fun n => ?_⟩
  exact sub_add_cancel _ _

end
end AntiInductiveDice.Edge
