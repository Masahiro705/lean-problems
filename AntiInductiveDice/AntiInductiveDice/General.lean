import AntiInductiveDice.FourierDCT
import AntiInductiveDice.Inversion
namespace AntiInductiveDice.Edge
open MeasureTheory Filter Topology Set
noncomputable section
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}

def coeff (μ : Measure ℝ) := (raw μ).cumulant

theorem all_orders {k : ℕ} (hk : k ≤ 2) (hg : grid μ α) (hs : maximal μ)
    (hm : mom μ 1 = 0) (hv : 0 < mom μ 2)
    (hint : MemLp id ((2*k+3 : ℕ) : ENNReal) μ) :
    let R := fun n : ℕ => (n:ℝ)^k * (Real.sqrt n * gap μ n -
      approxGap (coeff μ) n (shift α n))
    (∃ C : ℝ, ∀ᶠ n in atTop, |R n| ≤ C) ∧
    (k = 2 ∨ Tendsto R atTop (𝓝 0)) := by
  have hr : (coeff μ).r < 0 := by change -mom μ 2/2 < 0; linarith
  have hi : Integrable id μ := hint.integrable (by exact_mod_cast (by omega : 1 ≤ 2*k+3))
  exact fourier_asymptotics hk hr continuous_charFun (by simp [charFun_zero])
    (maximal_strict hs) (Expansion.log hk (char_expansion hk hm hint)) (shift_mem α)
    (fun n _ => inversion hg hi n)

theorem seventh_order (hg : grid μ α) (hs : maximal μ)
    (hm : mom μ 1 = 0) (hv : 0 < mom μ 2) (hint : MemLp id 7 μ) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |(n:ℝ)^2 * (Real.sqrt n * gap μ n -
      (lead (coeff μ) (shift α n) + nextTerm (coeff μ) (shift α n)/n))| ≤ C :=
  (all_orders (k := 2) le_rfl hg hs hm hv (by norm_num; exact hint)).1

theorem fifth_order (hg : grid μ α) (hs : maximal μ)
    (hm : mom μ 1 = 0) (hv : 0 < mom μ 2) (hint : MemLp id 5 μ) :
    Tendsto (fun n : ℕ => (n:ℝ)*(Real.sqrt n*gap μ n - lead (coeff μ) (shift α n)) -
      nextTerm (coeff μ) (shift α n)) atTop (𝓝 0) := by
  have h := (all_orders (k := 1) (by decide) hg hs hm hv
    (by norm_num; exact hint)).2.resolve_left (by decide)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold approxGap
  field_simp
  ring

private theorem next_bounded (c : Coeff) :
    ∃ C : ℝ, ∀ u ∈ Ico (0:ℝ) 1, |nextTerm c u| ≤ C := by
  let F := fun u => (q u/(-2*c.r) + 3*((1-2*u)*c.d + 2*c.b + c.a*(u*(1-u)-1/6))/(-2*c.r)^2 +
    15*(2*c.a*c.d - (1-2*u)*c.a^2/2)/(-2*c.r)^3 - 35*c.a^3/(-2*c.r)^4) /
      Real.sqrt (2*Real.pi*(-2*c.r))
  have hc : Continuous (fun u => |F u|) := by unfold F q; fun_prop
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc.continuousOn
  refine ⟨max |nextTerm c 0| |F x|,fun u hu => ?_⟩
  by_cases h : u = 0
  · subst u; exact le_max_left _ _
  have he : nextTerm c u = F u := by simp [nextTerm,ltwo,lthree,saw,eps,h,F]
  rw [he]
  exact le_trans (hx (show u ∈ Icc (0:ℝ) 1 from ⟨hu.1,hu.2.le⟩)) (le_max_right _ _)

theorem third_order (hg : grid μ α) (hs : maximal μ)
    (hm : mom μ 1 = 0) (hv : 0 < mom μ 2) (hint : MemLp id 3 μ) :
    Tendsto (fun n : ℕ => Real.sqrt n*gap μ n - lead (coeff μ) (shift α n))
      atTop (𝓝 0) := by
  have h := (all_orders (k := 0) (by decide) hg hs hm hv
    (by norm_num; exact hint)).2.resolve_left (by decide)
  obtain ⟨C,hC⟩ := next_bounded (coeff μ)
  have hn : Tendsto (fun n : ℕ => nextTerm (coeff μ) (shift α n)/n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := C) |>.div_atTop tendsto_natCast_atTop_atTop)
    refine Eventually.of_forall fun n => ?_
    rw [Real.norm_eq_abs,abs_div,show |(n:ℝ)| = (n:ℝ) from abs_of_nonneg (Nat.cast_nonneg n)]
    exact div_le_div_of_nonneg_right (hC _ (shift_mem α n)) (by positivity)
  have h' := h.add hn
  rw [zero_add] at h'
  exact h'.congr fun n => by unfold approxGap; ring

end
end AntiInductiveDice.Edge
