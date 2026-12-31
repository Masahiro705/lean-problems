import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Problem 6. From complex polynomials to invariant multisets

Use products of `a - X` to absorb the leading sign.  This makes the functional
equation multiplicative over the roots.  The second part counts fixed points
of the iterates and computes their sum, including the exceptional first iterate.
-/

namespace Jyoya.Problem6

open Polynomial

set_option autoImplicit false

noncomputable section

def f (a : ℂ) : ℂ := a ^ 2 - 2

/-- Using degree in `WithBot ℕ` excludes the zero polynomial even in degree zero. -/
def IsSolution (n : ℕ) (P : ℂ[X]) : Prop :=
  P.degree = (n : WithBot ℕ) ∧ P.comp (X ^ 2 - 2) = P * P.comp (-X)

private def pack (s : Multiset ℂ) : ℂ[X] := C ((-1) ^ s.card) * ofMultiset s

private theorem pack_roots (s : Multiset ℂ) : (pack s).roots = s := by
  rw [pack, roots_C_mul _ (by simp), roots_ofMultiset]

private theorem pack_degree (s : Multiset ℂ) : (pack s).degree = (s.card : WithBot ℕ) := by
  have h : pack s ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr (by simp)) (monic_multisetProd_X_sub_C s).ne_zero
  rw [degree_eq_natDegree h, (IsAlgClosed.splits _).natDegree_eq_card_roots,
    pack_roots]

private theorem pack_cons (a : ℂ) (s : Multiset ℂ) :
    pack (a ::ₘ s) = (C a - X) * pack s := by
  simp only [pack, ofMultiset_apply, Multiset.map_cons, Multiset.prod_cons,
    Multiset.card_cons, pow_succ, map_mul, map_neg, map_one]
  ring

private theorem pack_mul (s : Multiset ℂ) :
    pack s * (pack s).comp (-X) = (pack (s.map f)).comp (X ^ 2 - 2) := by
  induction s using Multiset.induction_on with
  | empty => simp [pack]
  | @cons a s ih =>
    rw [Multiset.map_cons, pack_cons, pack_cons, mul_comp, mul_comp, sub_comp, sub_comp,
      C_comp, C_comp, X_comp, X_comp, ← ih]
    simp only [f, map_sub, map_pow, map_ofNat]
    ring

private theorem comp_inj {P Q : ℂ[X]}
    (h : P.comp (X ^ 2 - 2) = Q.comp (X ^ 2 - 2)) : P = Q := by
  apply Polynomial.funext
  intro a
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (a + 2) (by decide : 0 < 2)
  have e : eval b (X ^ 2 - 2 : ℂ[X]) = a := by simp [hb]
  simpa only [eval_comp, e] using congrArg (eval b) h

private theorem decompose {P : ℂ[X]} (hp : P ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ P = C c * pack P.roots := by
  refine ⟨P.leadingCoeff / (-1) ^ P.roots.card,
    div_ne_zero (leadingCoeff_ne_zero.mpr hp) (by simp), ?_⟩
  rw [pack, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ (by simp), ofMultiset_apply]
  exact (IsAlgClosed.splits P).eq_prod_roots

private theorem classify {n : ℕ} {P : ℂ[X]} (h : IsSolution n P) :
    P.roots.card = n ∧ P.roots.map f = P.roots ∧ pack P.roots = P := by
  have hp : P ≠ 0 := by
    intro e
    simpa [e] using h.1
  have d : P.roots.card = n := by
    rw [← (IsAlgClosed.splits P).natDegree_eq_card_roots]
    simpa only [degree_eq_natDegree hp, Nat.cast_inj] using h.1
  obtain ⟨c, hc, he⟩ := decompose hp
  have e := h.2
  rw [he, mul_comp, mul_comp, C_comp, C_comp, mul_mul_mul_comm, pack_mul,
    mul_assoc] at e
  replace e := mul_left_cancel₀ (C_ne_zero.mpr hc) e
  have heq : pack P.roots = C c * pack (P.roots.map f) := by
    apply comp_inj
    rw [mul_comp, C_comp]
    exact e
  have hr : P.roots.map f = P.roots := by
    have er := congrArg roots heq
    rw [roots_C_mul _ hc, pack_roots, pack_roots] at er
    exact er.symm
  rw [hr] at heq
  exact ⟨d, hr, heq.trans he.symm⟩

/-- Polynomial solutions are in bijection with invariant root multisets. -/
def polyEquiv (n : ℕ) : {P : ℂ[X] // IsSolution n P} ≃
    {s : Multiset ℂ // s.card = n ∧ s.map f = s} where
  toFun p := ⟨p.val.roots, (classify p.property).1, (classify p.property).2.1⟩
  invFun s := ⟨pack s.val, by rw [pack_degree, s.property.1], by rw [pack_mul, s.property.2]⟩
  left_inv p := Subtype.ext (classify p.property).2.2
  right_inv s := Subtype.ext (pack_roots _)

@[simp] theorem polyEquiv_val (n : ℕ) (p : {P : ℂ[X] // IsSolution n P}) :
    (polyEquiv n p).val = p.val.roots := rfl

private def iterPoly : ℕ → ℂ[X]
  | 0 => X
  | k + 1 => iterPoly k ^ 2 - 2

private theorem eval_iterPoly (k : ℕ) (z : ℂ) :
    eval z (iterPoly k) = f^[k] z := by
  induction k with
  | zero => simp [iterPoly]
  | succ k ih =>
    rw [iterPoly, eval_sub, eval_pow, eval_ofNat, ih, Function.iterate_succ_apply']
    rfl

private theorem iterPoly_data (k : ℕ) :
    (iterPoly k).Monic ∧ (iterPoly k).natDegree = 2 ^ k ∧ (iterPoly k).nextCoeff = 0 := by
  induction k with
  | zero => simp [iterPoly, monic_X, nextCoeff]
  | succ k ih =>
    obtain ⟨hm, hd, hc⟩ := ih
    have hp : 1 < (iterPoly k ^ 2).natDegree := by
      rw [natDegree_pow, hd, mul_comm, ← pow_succ]
      exact Nat.one_lt_two_pow (Nat.succ_ne_zero _)
    have hlt : (2 : ℂ[X]).natDegree < (iterPoly k ^ 2).natDegree := by
      rw [natDegree_ofNat]
      omega
    have hdeg := natDegree_sub_eq_left_of_natDegree_lt hlt
    rw [iterPoly]
    refine ⟨(hm.pow 2).sub_of_left (degree_lt_degree hlt), ?_, ?_⟩
    · rw [hdeg, natDegree_pow, hd, pow_succ, mul_comm]
    · rw [nextCoeff_of_natDegree_pos (by rw [hdeg]; omega), hdeg, coeff_sub,
        ← nextCoeff_of_natDegree_pos (by omega), hm.nextCoeff_pow, hc,
        coeff_eq_zero_of_natDegree_lt (by rw [natDegree_ofNat]; omega)]
      simp

/-- A differential identity for the doubling map and all of its iterates. -/
private theorem derivative_identity (k : ℕ) (z : ℂ) :
    (z ^ 2 - 4) * eval z (derivative (iterPoly k)) ^ 2 =
      4 ^ k * (eval z (iterPoly k) ^ 2 - 4) := by
  induction k with
  | zero => simp [iterPoly]
  | succ k ih =>
    rw [iterPoly, derivative_sub, derivative_pow, derivative_ofNat, sub_zero, eval_mul,
      eval_mul, eval_C, eval_pow, eval_sub, eval_pow, eval_ofNat, pow_succ]
    norm_num
    linear_combination 4 * eval z (iterPoly k) ^ 2 * ih

private theorem derivative_at_two (k : ℕ) :
    eval 2 (derivative (iterPoly k)) = 4 ^ k := by
  induction k with
  | zero => simp [iterPoly]
  | succ k ih =>
    rw [iterPoly, derivative_sub, derivative_pow, derivative_ofNat, sub_zero, eval_mul,
      eval_mul, eval_C, eval_pow, eval_iterPoly,
      Function.iterate_fixed (show f 2 = 2 by norm_num [f]), ih, pow_succ]
    norm_num
    ring

/-- A multiple root would have multiplier one. The identity forces its square to
be four, hence it must be the fixed point 2, whose multiplier is 4^k. -/
private theorem iterPoly_separable (k : ℕ) (hk : 0 < k) :
    (iterPoly k - X).Separable := by
  rw [separable_def, isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro z
  simp only [coe_aeval_eq_eval, derivative_sub, derivative_X, eval_sub, eval_X, eval_one,
    ne_eq, sub_eq_zero]
  refine or_iff_not_imp_left.mpr fun hz hd => ?_
  replace hz := not_not.mp hz
  have h4 : (4 : ℂ) ^ k ≠ 1 := by
    exact_mod_cast (Nat.one_lt_pow hk.ne' (by decide : 1 < 4)).ne'
  have hs := derivative_identity k z
  rw [hd, hz, one_pow, mul_one] at hs
  have hz4 : z ^ 2 - 4 = 0 := by
    by_contra hn
    exact h4 (mul_right_cancel₀ hn (hs.symm.trans (one_mul _).symm))
  have hz2 : z = 2 := by
    rw [eval_iterPoly] at hz
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Function.iterate_succ_apply, show f z = 2 by rw [f, sub_eq_zero.mp hz4]; norm_num,
        Function.iterate_fixed (show f 2 = 2 by norm_num [f])] at hz
    exact hz.symm
  rw [hz2, derivative_at_two] at hd
  exact h4 hd

/-- The k-th iterate has exactly 2^k distinct fixed points. Their sum vanishes
except for k = 1, when subtracting X changes the next-to-leading coefficient. -/
theorem fixed (k : ℕ) (hk : 0 < k) :
    ∃ s : Finset ℂ, (∀ a, a ∈ s ↔ f^[k] a = a) ∧ s.card = 2 ^ k ∧
      ∑ a ∈ s, a = (if k = 1 then 1 else 0) := by
  obtain ⟨hm, hd, hc⟩ := iterPoly_data k
  have hp := Nat.one_lt_two_pow hk.ne'
  have hlt : (X : ℂ[X]).natDegree < (iterPoly k).natDegree := by
    rw [natDegree_X, hd]
    exact hp
  have hmonic := hm.sub_of_left (degree_lt_degree hlt)
  have hdeg := natDegree_sub_eq_left_of_natDegree_lt hlt
  have hs := IsAlgClosed.splits (iterPoly k - X)
  refine ⟨⟨_, nodup_roots (iterPoly_separable k hk)⟩, ?_, ?_, ?_⟩
  · intro a
    change a ∈ (iterPoly k - X).roots ↔ _
    rw [mem_roots hmonic.ne_zero, IsRoot.def, eval_sub, eval_X, eval_iterPoly, sub_eq_zero]
  · change (iterPoly k - X).roots.card = _
    rw [← hs.natDegree_eq_card_roots, hdeg, hd]
  · rw [Finset.sum_mk, Multiset.map_id', ← neg_inj,
      ← hs.nextCoeff_eq_neg_sum_roots_of_monic hmonic,
      nextCoeff_of_natDegree_pos (by rw [hdeg, hd]; omega), hdeg, coeff_sub,
      ← nextCoeff_of_natDegree_pos (by omega), hc, coeff_X, hd, zero_sub, neg_inj]
    by_cases he : k = 1
    · simp [he]
    have hbig := Nat.pow_lt_pow_right (by decide : 1 < 2) (show 1 < k by omega)
    rw [if_neg (by omega), if_neg he]

end

end Jyoya.Problem6
