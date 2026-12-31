import S4Lean.Local
import S4Lean.Shift
import S4Lean.Theta

namespace Sigma4.ATG
open Real Finset

/-- The predicted values may depend jointly on every central count.
D encodes nine times a variance bound, so the gap is an integer test. -/
theorem collision {A B U : Type*} [Fintype A] [Fintype B] [Fintype U]
    (d D : U → ℕ) (h : ∀ q, 27 ≤ D q)
    (b : A → B) (X : A → ∀ q, Fin (d q + 1)) (p : B → U → ℝ)
    (moment : ∀ q, ∑ x, (2 * ((X x q).val:ℝ) - d q - p (b x) q)^2 ≤
      (Fintype.card A : ℝ) * ((D q : ℝ) / 9))
    (gap : Fintype.card B ^ 2 * 427 ^ Fintype.card U * ∏ q, D q <
      Fintype.card A ^ 2 * 900 ^ Fintype.card U) :
    ¬ Function.Injective (fun x => (b x, X x)) := by
  classical
  intro inj
  have lower (q : U) : 3 ≤ (D q : ℝ)/9 := by
    have hq : (27:ℝ) ≤ D q := by exact_mod_cast h q
    linarith
  have bound := quadratic d (fun q => D q / (9:ℝ)) lower b X p inj moment (fun q a => by
    have shift := theta_shift _ (lower q) (d q) a
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (sum_nonneg fun _ _ => (exp_pos _).le) shift 2) (exp_pos 1).le).trans
      (theta_bound _ (lower q)))
  have scale (q : U) : (427:ℝ) / 100 * (D q / 9) = (427 / 900 : ℝ) * D q := by ring
  simp_rw [scale] at bound
  rw [prod_mul_distrib, prod_const, card_univ, div_pow, div_mul_eq_mul_div,
    ← mul_div_assoc, le_div_iff₀ (by positivity), ← mul_assoc] at bound
  exact gap.not_ge (by exact_mod_cast bound)

end Sigma4.ATG
