import S4Lean.Compute
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Bounding the second moment with repeated colors

Each residual row is sorted by tree color. A checked interval around
each entry bounds the number of entries of the same color. Different
colors have zero cross moment by flipping one of the two trees.
-/

namespace Sigma4
open Finset

private theorem color_card {d : ℕ} {color lo hi : Fin d → ℕ}
    (h : spanTest d color lo hi = true) (i : Fin d) :
    #{j | color j = color i} ≤ hi i - lo i := by
  simp only [spanTest, Bool.and_eq_true, every_iff, decide_eq_true_eq] at h
  obtain ⟨adj, bounds⟩ := h
  have mono : Monotone color := by
    cases d with
    | zero => exact Fin.elim0 i
    | succ d =>
      apply Fin.monotone_iff_le_succ.mpr
      intro k
      have hk := adj k.castSucc
      rw [dite_eq_left (show k.castSucc.val + 1 < d + 1 from Nat.succ_lt_succ k.isLt)] at hk
      exact of_decide_eq_true hk
  rw [← Nat.card_Ico]
  apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
  intro j hj
  have eq := (mem_filter.mp hj).2
  obtain ⟨⟨⟨li, _⟩, left⟩, right⟩ := bounds i
  refine mem_Ico.mpr ⟨?_, ?_⟩
  · by_contra! hj
    have hl : 0 < lo i ∧ lo i - 1 < d := by omega
    rw [dite_eq_left hl] at left
    have le := mono (show j ≤ ⟨lo i - 1, hl.2⟩ from Nat.le_sub_one_of_lt hj)
    exact (of_decide_eq_true left).not_ge (eq ▸ le)
  · by_contra! hj
    have hr : hi i < d := by omega
    rw [dite_eq_left hr] at right
    have le := mono (show (⟨hi i, hr⟩ : Fin d) ≤ j from hj)
    exact (of_decide_eq_true right).not_ge (eq ▸ le)

/-- The moment bound uses the number of ordered same-color pairs,
including pairs of repeated occurrences of a single input. -/
theorem repeated_moment (d : ℕ) (color lo hi : Fin d → ℕ) {A : Type} [Fintype A]
    (bit : A → Fin d → Bool) (flip : ℕ → A ≃ A)
    (hflip : ∀ c x k, bit (flip c x) k = (decide (color k = c) ^^ bit x k))
    (f : A → Fin (d+1)) (hf : ∀ x, (f x).val = ∑ k, if bit x k then 1 else 0)
    (a : ℕ) (h : spanTest d color lo hi = true) :
    ∑ x, penalty d a (f x).val ≤ Fintype.card A * (a * total d (fun k => hi k - lo k)) := by
  let s (x : A) (i : Fin d) : ℤ := if bit x i then 1 else -1
  have cross (i j : Fin d) : ∑ x, s x i * s x j ≤
      if color j = color i then (Fintype.card A : ℤ) else 0 := by
    split
    · have unit (x : A) : s x i * s x j ≤ 1 := by
        unfold s
        split <;> split <;> decide
      simpa using (sum_le_sum (s := univ) fun x _ => unit x)
    · rename_i ne
      have sign (x : A) :
          s (flip (color i) x) i * s (flip (color i) x) j = -(s x i * s x j) := by
        simp only [s, hflip, ne, decide_false, decide_true, Bool.true_xor, Bool.false_xor]
        cases bit x i <;> cases bit x j <;> decide
      have e := Equiv.sum_comp (flip (color i)) (fun x => s x i * s x j)
      simp only [sign, sum_neg_distrib] at e
      omega
  have pairBound (i : Fin d) :
      (∑ j, ∑ x, s x i * s x j) ≤ (Fintype.card A : ℤ) * ↑(hi i - lo i) := by
    refine (sum_le_sum (fun j _ => cross i j)).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (color_card h i)) (Int.natCast_nonneg _)
  have center (x : A) : ∑ i, s x i = 2 * ((f x).val : ℤ) - d := by
    have hs (i : Fin d) : s x i = 2 * ((if bit x i then 1 else 0 : ℕ) : ℤ) - 1 := by
      unfold s
      split <;> decide
    simp only [hs, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, sum_const,
      card_univ, nsmul_eq_mul, mul_one, ← hf, Fintype.card_fin]
  have point (x : A) : (penalty d a (f x).val : ℤ) = a * (∑ i, s x i)^2 := by
    rw [center, penalty, Nat.cast_mul, Nat.cast_pow]
    rw [show 2 * (f x).val - d + (d - 2 * (f x).val) =
      (2 * ((f x).val : ℤ) - d).natAbs by omega, Int.natAbs_sq]
  have moment : (∑ x, (∑ i, s x i)^2) ≤
      (Fintype.card A : ℤ) * ∑ i, ↑(hi i - lo i) := by
    simp only [sq, sum_mul_sum]
    rw [sum_comm, mul_sum]
    exact sum_le_sum fun i _ => by rw [sum_comm]; exact pairBound i
  rw [total_eq]
  have hm := mul_le_mul_of_nonneg_left moment (Int.natCast_nonneg a)
  rw [mul_sum, mul_left_comm (a : ℤ) (Fintype.card A : ℤ)] at hm
  simp only [← point] at hm
  exact_mod_cast hm

end Sigma4
