module

public import Gamma796.Exact

@[expose] public section

/-! An exact series for Γ with nonnegative, computable rational terms.
There is no supremum or real arithmetic in the algorithm for a term. -/

namespace Erdos796.Enumeration

open Filter Topology

theorem optimum_one : optimum 1 = 0 := by decide +kernel

def increment (k : ℕ) : ℚ := optimum (k+2) - optimum (k+1)

theorem increment_nonneg (k : ℕ) : 0 ≤ (increment k : ℝ) := by
  rw [increment, Rat.cast_sub, cast_optimum, cast_optimum]
  exact sub_nonneg.mpr (finiteOptimum_monotone (Nat.le_succ _))

theorem partial_sum (n : ℕ) :
    (∑ k ∈ Finset.range n, (increment k : ℝ)) = finiteOptimum (n+1) := by
  have h : finiteOptimum 1 = 0 := by rw [← cast_optimum, optimum_one, Rat.cast_zero]
  simp only [increment, Rat.cast_sub, cast_optimum]
  rw [Finset.sum_range_sub (fun j => finiteOptimum (j+1)), Nat.zero_add, h, sub_zero]

theorem hasSum_increment : HasSum (fun k => (increment k : ℝ)) Gamma := by
  rw [hasSum_iff_tendsto_nat_of_nonneg increment_nonneg]
  simp only [partial_sum]
  exact finiteOptimum_tendsto.comp (tendsto_add_atTop_nat 1)

theorem Gamma_eq_series : Gamma = ∑' k, (increment k : ℝ) :=
  hasSum_increment.tsum_eq.symm

theorem series_remainder {n : ℕ} (hn : 0 < n) :
    0 < Gamma - (∑ k ∈ Finset.range (n^6), (increment k : ℝ)) ∧
    Gamma - (∑ k ∈ Finset.range (n^6), (increment k : ℝ)) ≤
      (sixthPowerWidth n : ℝ) := by
  rw [partial_sum]
  exact finiteOptimum_sixthPower hn

/-- These open rational intervals uniquely specify Γ. -/
theorem eq_Gamma_iff (x : ℝ) :
    x = Gamma ↔ ∀ t : ℕ, 0 < t →
      0 < x - (approx t : ℝ) ∧ x - (approx t : ℝ) < 1 / (t : ℝ) := by
  constructor
  · rintro rfl t ht
    exact approx_spec ht
  · intro h
    have lim (y : ℝ) (hy : ∀ t : ℕ, 0 < t →
        0 < y - (approx t : ℝ) ∧ y - (approx t : ℝ) < 1 / (t : ℝ)) :
        Tendsto (fun t => (approx t : ℝ)) atTop (𝓝 y) := by
      have lower : Tendsto (fun t : ℕ => y - 1 / (t : ℝ)) atTop (𝓝 y) := by
        simpa only [sub_zero] using
          (tendsto_const_nhds (x := y)).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
      · filter_upwards [eventually_ge_atTop 1] with t ht
        linarith [(hy t ht).2]
      · filter_upwards [eventually_ge_atTop 1] with t ht
        exact (sub_pos.mp (hy t ht).1).le
    exact tendsto_nhds_unique (lim x h) (lim Gamma (fun _ ht => approx_spec ht))

end Erdos796.Enumeration
