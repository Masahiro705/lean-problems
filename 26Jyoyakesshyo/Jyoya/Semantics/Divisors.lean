import Jyoya.Problem1

/-!
# Problem 1. Positive divisors over the integers

Transport the natural-number divisibility test to ℤ and verify the real square-root
bound by an equivalent integer inequality, including the upper endpoint.
-/

namespace Jyoya.Problem1

/-- The same divisor condition over the integers with positivity explicit. -/
theorem divisor_iff (m : ℕ) (hm : 0 < m) :
    (∃ d : ℕ, d ∣ m ^ 2 ∧ m < d ∧ (d : ℝ) ≤ m + Real.sqrt m + 1) ↔
    ∃ d : ℤ, 0 < d ∧ d ∣ (m : ℤ)^2 ∧ (m : ℤ) < d ∧
      (d : ℝ) ≤ (↑(m : ℤ) : ℝ) + Real.sqrt ↑(m : ℤ) + 1 := by
  constructor
  · rintro ⟨d, hd, hlt, hu⟩
    refine ⟨d, ?_, ?_, ?_, ?_⟩
    · exact_mod_cast hm.trans hlt
    · exact_mod_cast hd
    · exact_mod_cast hlt
    · simpa using hu
  · rintro ⟨d, hd, hdvd, hlt, hu⟩
    lift d to ℕ using hd.le
    exact ⟨d, by exact_mod_cast hdvd, by exact_mod_cast hlt, by simpa using hu⟩

/-- The closed upper endpoint uses the real square root. Squaring the
nonnegative gap d-m-1 gives an equivalent entirely integral test. -/
theorem upper_iff (m d : ℤ) (hm : 0 < m) (hmd : m < d) :
    (d : ℝ) ≤ (m : ℝ) + Real.sqrt (m : ℝ) + 1 ↔ (d - m - 1)^2 ≤ m := by
  have hg : 0 ≤ (d : ℝ) - m - 1 := by exact_mod_cast (show 0 ≤ d - m - 1 by omega)
  have hm' : 0 ≤ (m : ℝ) := by exact_mod_cast hm.le
  rw [show ((d : ℝ) ≤ (m : ℝ) + Real.sqrt (m : ℝ) + 1) ↔
      (d : ℝ) - m - 1 ≤ Real.sqrt (m : ℝ) by constructor <;> intro h <;> linarith,
      Real.le_sqrt hg hm']
  norm_cast

theorem solution_integer (m : ℤ) (hm : 0 < m) :
    (∃ d : ℤ, 0 < d ∧ d ∣ m^2 ∧ m < d ∧ (d : ℝ) ≤ (m : ℝ) + Real.sqrt m + 1) ↔
      ∃ t : ℤ, 0 < t ∧ m = t * (t+1) := by
  lift m to ℕ using hm.le
  have hm' : 0 < m := by exact_mod_cast hm
  rw [← divisor_iff m hm', solution m hm']
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨t, by exact_mod_cast ht, by exact_mod_cast h⟩
  · rintro ⟨t, ht, h⟩
    lift t to ℕ using ht.le
    exact ⟨t, by exact_mod_cast ht, by exact_mod_cast h⟩

end Jyoya.Problem1
