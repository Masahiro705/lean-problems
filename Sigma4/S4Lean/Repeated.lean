import S4Lean.Compute
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Bounding the second moment with repeated colors

Each residual row is sorted by tree color. A checked interval around
each entry bounds the number of entries of the same color. Different
colors have zero cross moment by flipping one of the two trees.
-/

namespace Sigma4
open Finset

private theorem color_card {d : ℕ} {color lo hi : Fin d → ℕ}
    (h : spans d color lo hi = true) (i : Fin d) :
    #{j | color j = color i} ≤ hi i - lo i := by
  simp only [spans, Bool.and_eq_true, every_iff, decide_eq_true_eq] at h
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

/-- A color class of size k charges each member at most k times
its individual second moment, even if positions repeat. -/
theorem repeated_moment (d : ℕ) (color lo hi cost : Fin d → ℕ) {A : Type} [Fintype A]
    (z : A → Fin d → ℝ) (flip : ℕ → A ≃ A)
    (toggle : ∀ c x i, z (flip c x) i = if color i = c then -z x i else z x i)
    (m : ∀ i, ∑ x, (z x i)^2 ≤ (Fintype.card A : ℝ) * cost i)
    (h : spans d color lo hi = true) :
    ∑ x, (∑ i, z x i)^2 ≤ (Fintype.card A : ℝ) * (total d (fun i => (hi i - lo i) * cost i) : ℕ) := by
  let a (i j : Fin d) := if color j = color i then (Fintype.card A : ℝ) * cost i else 0
  have pair (i j : Fin d) : 2 * (∑ x, z x i * z x j) ≤ a i j + a j i := by
    by_cases e : color j = color i
    · simp only [a, e, ite_true]
      rw [mul_sum]
      refine le_trans ?_ (add_le_add (m i) (m j))
      rw [← sum_add_distrib]
      exact sum_le_sum fun x _ => by linarith [sq_nonneg (z x i - z x j)]
    · have eq := Equiv.sum_comp (flip (color i)) (fun x => z x i * z x j)
      simp only [toggle, e, ite_true, ite_false, neg_mul, sum_neg_distrib] at eq
      simp only [a, e, Ne.symm e, ite_false]
      linarith
  have all : 2 * (∑ x, (∑ i, z x i)^2) ≤ 2 * (∑ i, ∑ j, a i j) := by
    have t := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => pair i j
    simp only [← mul_sum, sum_add_distrib] at t
    rw [sum_comm (f := fun i j => a j i), ← two_mul] at t
    simp only [sq, sum_mul_sum]
    rw [sum_comm]
    simp_rw [show ∀ i, (∑ x, ∑ j, z x i * z x j) = ∑ j, ∑ x, z x i * z x j from
      fun _ => sum_comm]
    exact t
  refine (le_of_mul_le_mul_left all (by norm_num : (0:ℝ) < 2)).trans ?_
  rw [total_eq, Nat.cast_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  unfold a
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_left_comm, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (color_card h i)) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

end Sigma4
