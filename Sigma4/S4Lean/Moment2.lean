import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Sigma4

open Finset

/-- If each bit can be flipped without changing the others, twice the Hamming
weight minus the dimension has mean square exactly the dimension.
Only cancellation of the mixed second moments is needed. -/
theorem moment2 {A I : Type*} [Fintype A] [Fintype I]
    (d : ℕ) (bit : A → I → Bool) (flip : I → A ≃ A)
    (hflip : ∀ (i : I) (x : A), bit (flip i x) i = !(bit x i))
    (hfix : ∀ (i j : I) (x : A), i ≠ j → bit (flip i x) j = bit x j)
    (f : A → Fin (d+1)) (hf : ∀ a, (f a).val = ∑ i, if bit a i then 1 else 0)
    (hd : Fintype.card I = d) :
    (∑ x, (((2 * (f x).val - d) + (d - 2 * (f x).val) : ℕ) : ℝ) ^ 2) =
      (Fintype.card A : ℝ) * d := by
  classical
  let s (x : A) (i : I) : ℝ := if bit x i then 1 else -1
  have cross (i j : I) :
      ∑ x, s x i * s x j = if i = j then (Fintype.card A : ℝ) else 0 := by
    by_cases h : i = j
    · subst j
      have unit (x : A) : s x i * s x i = 1 := by unfold s; split <;> simp
      simp [unit]
    · simp only [h, ↓reduceIte]
      have sign (x : A) : s (flip i x) i * s (flip i x) j = -(s x i * s x j) := by
        simp only [s, hflip, hfix i j x h]
        cases bit x i <;> cases bit x j <;> simp
      have e := Equiv.sum_comp (flip i) (fun x => s x i * s x j)
      simp only [sign, sum_neg_distrib] at e
      linarith only [e]
  have center (x : A) : ∑ i, s x i = 2 * ((f x).val : ℝ) - d := by
    have hs (i : I) : s x i = 2 * ((if bit x i then 1 else 0 : ℕ) : ℝ) - 1 := by
      unfold s
      split <;> norm_num
    simp only [hs, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, sum_const,
      card_univ, nsmul_eq_mul, mul_one, ← hf, hd]
  have dist (x : A) :
      (((2 * (f x).val - d) + (d - 2 * (f x).val) : ℕ) : ℝ) ^ 2 =
        (∑ i, s x i) ^ 2 := by
    rw [center]
    rcases le_total (2 * (f x).val) d with h | h
    · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]
      push_cast
      ring
    · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
      push_cast
      ring
  calc
    _ = ∑ x, ∑ i, ∑ j, s x i * s x j := by
      refine sum_congr rfl fun x _ => ?_
      rw [dist, sq, sum_mul]
      simp only [mul_sum]
    _ = ∑ i, ∑ j, ∑ x, s x i * s x j := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    _ = _ := by simp [cross, hd, mul_comm]

end Sigma4
