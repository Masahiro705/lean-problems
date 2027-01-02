import AntiInductiveDice.Domination
import AntiInductiveDice.LogTaylor
namespace AntiInductiveDice.Edge
open MeasureTheory Filter Topology Set
noncomputable section

variable {ψ : ℝ → ℂ} {c : Coeff}

private theorem window_meas (hψ : Continuous ψ) (n : ℕ) (u : ℝ) :
    Measurable (windowF ψ n u) := by
  apply Measurable.indicator _ measurableSet_Ioo
  unfold kernelF realWeight imagWeight weight scale
  fun_prop

private theorem window_eval (n : ℕ) (hn : 0 < n) (u : ℝ) :
    (∫ x in Ioi (0:ℝ), windowF ψ n u x) =
      Real.sqrt n * ∫ t in (0:ℝ)..Real.pi, kernelF ψ n u t := by
  have hs : 0 < Real.sqrt (n:ℝ) := by positivity
  unfold windowF scale
  rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_comp_div _ hs.ne',zero_div,mul_div_cancel_right₀ _ hs.ne',smul_eq_mul]

/-- No rate assumptions on the translates: u may vary arbitrarily with n. -/
theorem fourier_asymptotics {k : ℕ} (hk : k ≤ 2) (hc : c.r < 0)
    (hψ : Continuous ψ) (hz : ψ 0 = 1) (hs : Strict ψ)
    (hex : Expansion (fun t => Complex.log (ψ t)) c k)
    {u : ℕ → ℝ} (hu : ∀ n, u n ∈ Ico (0:ℝ) 1)
    {Δ : ℕ → ℝ}
    (hid : ∀ n : ℕ, 0 < n → (∫ t in (0:ℝ)..Real.pi, kernelF ψ n (u n) t) = Real.pi*Δ n) :
    let R := fun n : ℕ => (n:ℝ)^k * (Real.sqrt n * Δ n - approxGap c n (u n))
    (∃ C : ℝ, ∀ᶠ n in atTop, |R n| ≤ C) ∧
    (k = 2 ∨ Tendsto R atTop (𝓝 0)) := by
  have hp : ∀ᶠ t in 𝓝[>] 0, ψ t ≠ 0 :=
    ((hψ.tendsto 0).eventually_ne (by rw [hz]; exact one_ne_zero)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨g,hg,hb,hl⟩ := domination hk hc hψ hs hp hex
  let F (n : ℕ) := errF ψ c k n (u n)
  have hm (n : ℕ) : AEStronglyMeasurable (F n) (volume.restrict (Ioi 0)) := by
    have hh := window_meas hψ n (u n)
    exact ((measurable_const.mul (hh.sub
      (by unfold profile P0 P1; fun_prop : Measurable (profile c n (u n)))))).aestronglyMeasurable
  have he (n : ℕ) (hn : 0 < n) : ∀ᵐ x ∂volume.restrict (Ioi 0), ‖F n x‖ ≤ g x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs]
    exact hb n hn _ (hu n) x hx
  have hi (n : ℕ) (hn : 0 < n) :
      (∫ x in Ioi (0:ℝ), F n x) = Real.pi *
        ((n:ℝ)^k * (Real.sqrt n * Δ n - approxGap c n (u n))) := by
    have hf := Integrable.mono' hg (hm n) (he n hn)
    have hsub : IntegrableOn (fun x => windowF ψ n (u n) x - profile c n (u n) x) (Ioi 0) := by
      refine IntegrableOn.congr_fun (hf.const_mul (((n:ℝ)^k)⁻¹)) ?_ measurableSet_Ioi
      intro x _
      change ((n:ℝ)^k)⁻¹ * ((n:ℝ)^k * _) = _
      rw [inv_mul_cancel_left₀ (by positivity : (n:ℝ)^k ≠ 0)]
    have hw : IntegrableOn (windowF ψ n (u n)) (Ioi 0) := by
      refine (hsub.add (profile_int hc n (u n))).congr_fun ?_ measurableSet_Ioi
      intro x _
      exact sub_add_cancel _ _
    unfold F errF
    rw [integral_const_mul, integral_sub hw (profile_int hc _ _),window_eval n hn,
      hid n hn,profile_integral hc]
    ring
  dsimp only
  constructor
  · refine ⟨(∫ x in Ioi (0:ℝ), g x)/Real.pi,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h := norm_integral_le_of_norm_le hg (he n hn)
    rw [hi n hn,Real.norm_eq_abs,abs_mul,abs_of_pos Real.pi_pos] at h
    rwa [le_div_iff₀ Real.pi_pos,mul_comm]
  rcases hl with h|h
  · exact Or.inl h
  right
  have hlim : Tendsto (fun n => ∫ x in Ioi (0:ℝ), F n x) atTop
      (𝓝 (∫ _x in Ioi (0:ℝ), (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence g
      (Eventually.of_forall hm) ((eventually_gt_atTop 0).mono he) hg ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact h u hu x hx
  have h' := hlim.div_const Real.pi
  rw [integral_zero,zero_div] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [hi n hn, mul_div_cancel_left₀ _ Real.pi_pos.ne']

end
end AntiInductiveDice.Edge
