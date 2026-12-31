import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# An integer weighted pigeonhole principle

General theory for the weighted certificate. The counting lemmas use natural numbers.
The proof is independent of the numerical data.
-/

namespace Sigma4.Short
open Finset

/-- A threshold form of AM–GM. Replace a pair a > K > b by K and a + b - K.
The sum stays fixed, the product increases, and K can be set aside. -/
theorem integer_amgm (s : Multiset ℕ) (K : ℕ) (hs : s.sum ≤ s.card * K) :
    s.prod ≤ K ^ s.card := by
  by_cases h : ∀ a ∈ s, a ≤ K
  · exact s.prod_le_pow_card K h
  push Not at h
  obtain ⟨a, ha, hKa⟩ := h
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.sum_cons, Multiset.card_cons, Nat.add_one_mul] at hs
  have low : ∃ b ∈ t, b < K := by
    by_contra! h
    have ht : t.card * K ≤ t.sum := Multiset.card_nsmul_le_sum h
    omega
  obtain ⟨b, hb, hbK⟩ := low
  obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hb
  rw [Multiset.sum_cons, Multiset.card_cons, Nat.add_one_mul] at hs
  have step := integer_amgm ((a + b - K) ::ₘ u) K (by
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.add_one_mul]
    omega)
  rw [Multiset.prod_cons, Multiset.card_cons] at step
  have balance : a * b ≤ K * (a + b - K) := by
    have e := Nat.sub_add_cancel (show K ≤ a + b by omega)
    nlinarith only [congrArg (K * ·) e, hKa, hbK]
  rw [Multiset.prod_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.card_cons,
    pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ K]
  exact (Nat.mul_le_mul_right _ balance).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left K step)
termination_by s.card
decreasing_by subst_vars; simp

/-- If each output y has integer weight w y and costs average strictly
below B, the number of distinct outputs cannot pay for all the inputs.
In the certificate T=24*101062, S=4096, D=T-72878 and B=72878*S. -/
theorem weighted_collision {A Y : Type*} [Fintype A] [Fintype Y]
    (f : A → Y) (w : Y → ℕ) (cost : A → ℕ) (T S D B : ℕ)
    (point : ∀ x, 2 ^ (T * S) ≤ w (f x) ^ S * 2 ^ cost x)
    (mean : ∑ x, cost x < Fintype.card A * B)
    (total : ∑ y, w y ≤ Fintype.card A * 2 ^ D)
    (budget : D * S + B ≤ T * S) :
    ¬ Function.Injective f := by
  classical
  intro hi
  have sm : ∑ x, w (f x) ≤ Fintype.card A * 2 ^ D := by
    rw [← sum_image (f := w) hi.injOn]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans total
  have gm : (∏ x, w (f x)) ≤ (2 ^ D) ^ Fintype.card A := by
    have h := integer_amgm (univ.val.map fun x => w (f x)) (2 ^ D)
      (by rw [Multiset.card_map]; exact sm)
    rw [Multiset.card_map] at h
    exact h
  have hp := prod_le_prod (s := univ) (fun i _ => point i)
  rw [prod_const, card_univ, prod_mul_distrib, prod_pow, prod_pow_eq_pow_sum] at hp
  have upper := hp.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left gm S))
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add] at upper
  refine (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) ?_).not_ge upper
  nlinarith only [mean, Nat.mul_le_mul_left (Fintype.card A) budget]

/-- The input can be any finite family of constrained bit strings. The
coordinate outputs need not be independent. A central row uses weight 1,
zero cost and L = 0, with its codomain restricted to the central values. -/
theorem coordinate_collision {A Q : Type*} [Fintype A] [Nonempty A]
    [Fintype Q] [DecidableEq Q] {Y : Q → Type*} [∀ q, Fintype (Y q)]
    (f : A → ∀ q, Y q) (w : ∀ q, Y q → ℕ) (cost : Q → A → ℕ)
    (L bound : Q → ℕ) (S C D : ℕ)
    (point : ∀ q x, 2 ^ (L q * S) ≤ w q (f x q) ^ S * 2 ^ cost q x)
    (mean : ∀ q, ∑ x, cost q x ≤ Fintype.card A * bound q)
    (total : ∏ q, ∑ y, w q y ≤ Fintype.card A * 2 ^ D)
    (rounding : ∑ q, bound q < C * S)
    (budget : D + C = ∑ q, L q) :
    ¬ Function.Injective f := by
  apply weighted_collision f (fun y => ∏ q, w q (y q)) (fun x => ∑ q, cost q x)
    (∑ q, L q) S D (C * S)
  · intro x
    have h := prod_le_prod (s := univ) (fun q _ => point q x)
    rwa [prod_pow_eq_pow_sum, ← sum_mul, prod_mul_distrib, prod_pow,
      prod_pow_eq_pow_sum] at h
  · rw [sum_comm]
    refine (sum_le_sum (fun q _ => mean q)).trans_lt ?_
    rw [← mul_sum]
    exact Nat.mul_lt_mul_of_pos_left rounding Fintype.card_pos
  · rwa [← Fintype.prod_sum]
  · rw [← add_mul, budget]

end Sigma4.Short
