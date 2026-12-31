import S4Lean.Core
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic

/-! The executable folds compute the cardinalities of the mathematical objects. -/
namespace Sigma4

theorem every_iff (n : ℕ) (f : Fin n → Bool) : every n f = true ↔ ∀ i, f i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    simp only [every, Fin.foldr_succ, Bool.and_eq_true, Fin.forall_fin_succ, and_comm]
    exact and_congr Iff.rfl (ih _)

theorem total_eq (n : ℕ) (f : Fin n → ℕ) : total n f = ∑ i, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, Fin.foldr_succ, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (ih _)

theorem multiply_eq (n : ℕ) (f : Fin n → ℕ) : multiply n f = ∏ i, f i := by
  induction n with
  | zero => simp [multiply]
  | succ n ih =>
    rw [multiply, Fin.foldr_succ, Fin.prod_univ_succ]
    exact congrArg (f 0 * ·) (ih _)

theorem masks_eq (t : ℕ) :
    masks t = (1 + (t+1)%2) * (t+1).choose ((t+1)/2) / 2 := by
  have eq (n : ℕ) : factorial n = n.factorial := by
    rw [factorial, multiply_eq]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.prod_univ_castSucc, Nat.factorial_succ, mul_comm]
      exact congrArg (fun z => (n+1) * z) ih
  simp only [masks, eq, Nat.choose_eq_factorial_div_factorial (Nat.div_le_self _ _)]

end Sigma4
