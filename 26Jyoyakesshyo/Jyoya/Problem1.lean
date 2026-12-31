import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # 1. Divisors just above the square root -/

namespace Jyoya.Problem1

/-- Translating a divisor by its distance from the centre squares that distance. -/
private lemma shift (m a : ℕ) : m + a ∣ m ^ 2 ↔ m + a ∣ a ^ 2 := by
  have he : m ^ 2 + (m + a) ^ 2 = a ^ 2 + 2 * m * (m + a) := by ring
  rw [Nat.dvd_add_iff_left (dvd_pow_self (m + a) (by decide : 2 ≠ 0)), he,
    ← Nat.dvd_add_iff_left (dvd_mul_left _ _)]

/-- The only positive integers in the question are products of consecutive positives. -/
theorem solution (m : ℕ) (hm : 0 < m) :
    (∃ d : ℕ, d ∣ m ^ 2 ∧ m < d ∧ (d : ℝ) ≤ m + Real.sqrt m + 1) ↔
    ∃ t : ℕ, 0 < t ∧ m = t * (t + 1) := by
  constructor
  · rintro ⟨d, hd, hlt, hu⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rw [Nat.add_assoc] at hd
    have hs : (t : ℝ) ≤ Real.sqrt m := by push_cast at hu; linarith
    have ht : t ^ 2 ≤ m := by exact_mod_cast (Real.le_sqrt (by positivity) (by positivity)).mp hs
    have h := (shift m (t+1)).mp hd
    have he : (t+1)^2 = m+(t+1) := by
      have hlo := Nat.le_of_dvd (by positivity) h
      have hu' : (t+1)^2 < 2 * (m+(t+1)) := by nlinarith
      obtain ⟨k,hk⟩ := h
      have hk1 : k = 1 := by
        by_contra hne
        rcases (show k = 0 ∨ 2 ≤ k by omega) with h0|h2
        · simp [h0] at hk
        · nlinarith
      simpa [hk1] using hk
    exact ⟨t, by nlinarith, by nlinarith⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(t+1)^2, ?_, by nlinarith, ?_⟩
    · rw [mul_pow]
      exact dvd_mul_left _ _
    · have h : (t : ℝ) ≤ Real.sqrt (↑(t * (t+1))) :=
        (Real.le_sqrt (by positivity) (by positivity)).mpr (by push_cast; nlinarith)
      push_cast at *
      nlinarith

end Jyoya.Problem1
