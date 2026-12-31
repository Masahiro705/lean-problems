module

public import Erdos796.MertensIdentity
public import Erdos796.MertensNumerics

@[expose] public section
namespace Erdos796

open Real Finset
open MertensNumerics

theorem mertens_eq_correction : Mertens.M =
    eulerMascheroniConstant - ∑' p, correction p := by
  rw [Mertens.M.eq, Mertens.γ.eq_eulerMascheroni]
  rw [sub_eq_add_neg, ← tsum_neg]
  congr 1
  apply tsum_congr
  intro p
  by_cases hp : p.Prime <;> simp [correction,hp] <;> ring

/-- A positive, summable correction series over proper prime powers. -/
theorem mertens_eq_prime_power_series : Mertens.M =
    eulerMascheroniConstant - ∑' p : ℕ, if p.Prime then ∑' k, term p k else 0 := by
  rw [mertens_eq_correction]
  congr 1
  apply tsum_congr
  intro p
  by_cases hp : p.Prime
  · rw [ite_eq_left hp, correction_eq_prime_power_series hp]
  · simp [hp, correction]

theorem mertens_certified_bounds : (261:ℝ)/1000 < Mertens.M ∧ Mertens.M < 262/1000 := by
  have hg := gamma_bounds
  have hc := correction_bounds 2048 20 (by decide) (by decide)
  rw [corrLower2048,corrUpper2048] at hc
  rw [mertens_eq_correction]
  norm_num [scale, MertensNumericalCertificate.S] at hc
  constructor <;> linarith [hg.1,hg.2,hc.1,hc.2]

end Erdos796
