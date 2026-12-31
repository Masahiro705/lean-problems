import S4Lean.Geometry
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Equiv.Prod

/-!
# A predictor from a central row of length three

The central row reports the sign of its majority. Predict a child's sign
by one third of the report. After scaling by three the squared residual
takes values 4, 4 and 16 on the three masks, in some order.
-/

namespace Sigma4.Forest
open Finset

variable {I R J : Type} [Fintype I] [Fintype R] [Fintype J] (T : Forest I R J)

noncomputable def sign (b : Bool) : ℝ := if b then 1 else -1

noncomputable def signal (b : ∀ j, Fin (spread (T.t j))) (j : J) : ℝ :=
  2 * ((b j).val : ℝ) - 1

private def report {t : ℕ} (p : Bool) (m : Mask t) : ℤ :=
  2 * (((if p then t + 1 - m.val.card else m.val.card) - (t+1)/2 : ℕ) : ℤ) - 1

private lemma signal_eq (x : T.Input) (j : J) :
    T.signal (T.centralCount x) j = (report (T.bits x (T.parent j)) (x.2 j) : ℝ) := by
  simp only [signal, centralCount, T.center_formula, report, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast, Int.cast_one]

theorem signal_flip (j : J) (h : T.t j = 2) (c : ℕ) (x : T.Input) :
    T.signal (T.centralCount (T.flip c x)) j =
      if T.color (T.parent j) = c then -T.signal (T.centralCount x) j
      else T.signal (T.centralCount x) j := by
  have hr {t : ℕ} (ht : t = 2) (p : Bool) (m : Mask t) :
      report (!p) m = -report p m := by
    subst t
    revert p m
    decide +kernel
  rw [T.signal_eq, T.signal_eq, T.bits_flip]
  by_cases e : T.color (T.parent j) = c
  · rw [ite_eq_left e, decide_eq_true e, Bool.true_xor, hr h, Int.cast_neg]
    rfl
  · rw [ite_eq_right e, decide_eq_false e, Bool.false_xor]
    rfl

private def errorSq {t : ℕ} (k : Fin t) (m : Mask t) : ℤ :=
  4 * ((if k ∈ m.val then 3 else 0 : ℤ) - m.val.card)^2

private lemma error_eq {t : ℕ} (h : t = 2) (k : Fin t) (p : Bool) (m : Mask t) :
    (3 * sign (p ^^ decide (k ∈ m.val)) - (report p m : ℝ))^2 = (errorSq k m : ℝ) := by
  have hℤ : (3 * (if p ^^ decide (k ∈ m.val) then 1 else -1) - report p m)^2 =
      errorSq k m := by
    subst t
    revert k p m
    decide +kernel
  simpa only [sign, Int.cast_pow, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_ite,
    Int.cast_one, Int.cast_neg] using congrArg (Int.cast (R := ℝ)) hℤ

private lemma three_masks {t : ℕ} (h : t = 2) (k : Fin t) :
    (∑ m : Mask t, (errorSq k m : ℝ)) = ∑ _ : Mask t, (8 : ℝ) := by
  have hℤ : (∑ m : Mask t, errorSq k m) = ∑ _ : Mask t, (8 : ℤ) := by
    subst t
    revert k
    decide +kernel
  simpa only [Int.cast_sum, Int.cast_ofNat] using congrArg (Int.cast (R := ℝ)) hℤ

variable [DecidableEq J] [DecidableEq R]

theorem triple_moment (j : J) (k : Fin (T.t j)) (h : T.t j = 2) :
    ∑ x : T.Input, (3 * sign (T.bits x (T.child j k)) - T.signal (T.centralCount x) j)^2 =
      (Fintype.card T.Input : ℝ) * 8 := by
  simp only [T.bits_child, T.signal_eq, error_eq h]
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro _ _
  let e := Equiv.piSplitAt j (fun i => Mask (T.t i))
  rw [← e.symm.sum_comp, ← e.symm.sum_comp (fun _ => (8:ℝ)),
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro _ _
  simpa only [e, Equiv.piSplitAt_symm_apply, dite_true] using three_masks h k

end Sigma4.Forest
