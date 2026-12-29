module

public import Erdos796.GammaExplicitUpper

@[expose] public section

/-!
# Explicit one-sided tail bound for the variational problem

Keep the first J fibres intact and integrate the two Sidon powers only
on the remainder. No positivity hypothesis on the actual excess is needed.
-/

namespace Erdos796

open Filter Topology
open scoped Interval

/-- An upper error for truncation at any positive index. -/
noncomputable def gammaTailBound (J : ℕ) : ℝ :=
  6 * (J : ℝ) ^ (-(1 / 6 : ℝ)) + 9 / 2 * (J : ℝ) ^ (-(1 / 3 : ℝ))

theorem gammaTailBound_tendsto_zero :
    Tendsto gammaTailBound atTop (nhds 0) := by
  have h₆ : Tendsto (fun J : ℕ => (J : ℝ) ^ (-(1 / 6 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).comp
      tendsto_natCast_atTop_atTop
  have h₃ : Tendsto (fun J : ℕ => (J : ℝ) ^ (-(1 / 3 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp
      tendsto_natCast_atTop_atTop
  unfold gammaTailBound
  simpa only [mul_zero, add_zero] using (h₆.const_mul 6).add (h₃.const_mul (9 / 2))

private theorem sum_Ico_shiftedPSeriesTerm_le {J N : ℕ} (hJ : 0 < J) (hN : J ≤ N)
    {s : ℝ} (hs : 1 < s) :
    (∑ k ∈ Finset.Ico J N, shiftedPSeriesTerm s k) ≤
      (J : ℝ) ^ (-(s - 1)) / (s - 1) := by
  have hpos : (0 : ℝ) < J := by exact_mod_cast hJ
  have hle : (J : ℝ) ≤ N := by exact_mod_cast hN
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-s)) (Set.Icc (J : ℝ) N) := by
    apply (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : -s ≤ 0)).mono
    intro x hx
    exact hpos.trans_le hx.1
  have hzero : (0 : ℝ) ∉ [[(J : ℝ), (N : ℝ)]] := by
    rw [Set.uIcc_of_le hle]
    exact fun h => hpos.not_ge h.1
  calc
    (∑ k ∈ Finset.Ico J N, shiftedPSeriesTerm s k) ≤
        ∫ x in (J : ℝ)..(N : ℝ), x ^ (-s) := hanti.sum_le_integral_Ico hN
    _ = ((J : ℝ) ^ (-(s - 1)) - (N : ℝ) ^ (-(s - 1))) / (s - 1) := by
      rw [integral_rpow (Or.inr ⟨by linarith, hzero⟩),
        show -s + 1 = -(s - 1) by ring, div_neg]
      ring
    _ ≤ (J : ℝ) ^ (-(s - 1)) / (s - 1) :=
      div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by linarith)

/-- The same estimate applies to every finite tail, even before passing
to a convergent series. -/
theorem cofactorTerm_sum_Ico_le_tail {U : ℕ → Finset ℕ} (hU : Compatible U)
    {J N : ℕ} (hJ : 0 < J) (hN : J ≤ N) :
    (∑ k ∈ Finset.Ico J N, cofactorTerm U k) ≤ gammaTailBound J := by
  refine le_trans (b := ∑ k ∈ Finset.Ico J N, explicitPSeriesMajorant k) ?_ ?_
  · apply Finset.sum_le_sum
    intro k _
    exact (cofactorTerm_le_weightedMajorant
      (compatible_excess_le_explicitSidonMajorant U hU) k).trans
      (weightedMajorant_explicit_le_pseries k)
  · have h₆ := sum_Ico_shiftedPSeriesTerm_le hJ hN (show (1 : ℝ) < 7 / 6 by norm_num)
    have h₃ := sum_Ico_shiftedPSeriesTerm_le hJ hN (show (1 : ℝ) < 4 / 3 by norm_num)
    rw [show (7 / 6 : ℝ) - 1 = 1 / 6 by norm_num] at h₆
    rw [show (4 / 3 : ℝ) - 1 = 1 / 3 by norm_num] at h₃
    unfold explicitPSeriesMajorant gammaTailBound
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith

theorem cofactorValue_le_prefix_add_tail {U : ℕ → Finset ℕ} (hU : Compatible U)
    (hV : HasCofactorValue U) {J : ℕ} (hJ : 0 < J) :
    cofactorValue U ≤ (∑ k ∈ Finset.range J, cofactorTerm U k) + gammaTailBound J := by
  have hs : Summable (cofactorTerm U) := hV
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop J] with N hN
  rw [← Finset.sum_range_add_sum_Ico (cofactorTerm U) hN]
  exact add_le_add le_rfl (cofactorTerm_sum_Ico_le_tail hU hJ hN)

/-- Upgrade any uniform finite-prefix upper certificate to an upper bound for Γ. -/
theorem Gamma_le_prefix_bound_add_tail {J : ℕ} (hJ : 0 < J) {b : ℝ}
    (hb : ∀ U : ℕ → Finset ℕ, CompatiblePrefix J U →
      (∑ k ∈ Finset.range J, cofactorTerm U k) ≤ b) :
    Gamma ≤ b + gammaTailBound J := by
  rw [Gamma_eq_sSup_gammaScores]
  apply csSup_le gammaScores_nonempty
  rintro x ⟨U, hU, hV, rfl⟩
  exact (cofactorValue_le_prefix_add_tail hU hV hJ).trans
    (add_le_add (hb U (compatible_compatiblePrefix hU)) le_rfl)

end Erdos796
