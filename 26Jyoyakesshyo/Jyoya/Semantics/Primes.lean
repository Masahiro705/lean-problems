import Jyoya.Problem5
import Mathlib.Data.Nat.Factorization.Defs

/-!
# Problem 5. Positive integer quotients

Verify that the denominator is nonzero for every positive q and that the exact
rational quotient is a positive integer precisely under the stated sign and
divisibility conditions in ℤ.
-/

namespace Jyoya.Problem5

/-- The two sides of p² = 2⁵q² have opposite 2-adic valuation parity.
No primality assumption, positivity of the quotient, or solution theorem is needed. -/
theorem denominator_ne_zero (p q : ℕ) (hq : 0 < q) :
    (p : ℚ)^2 - 32 * (q : ℚ)^2 ≠ 0 := by
  intro hz
  have h : p^2 = 32*q^2 := by exact_mod_cast (sub_eq_zero.mp hz)
  rw [show (32 : ℕ) = 2^5 by decide] at h
  have hv := congrArg (fun n : ℕ => n.factorization 2) h
  have hq' : q^2 ≠ 0 := by positivity
  simp only [Nat.factorization_mul (by decide : (2:ℕ)^5 ≠ 0) hq',
    Nat.prime_two.factorization_pow, Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul] at hv
  omega

/-- For a positive integer numerator, the exact rational quotient is
a positive integer precisely when the denominator is a positive divisor. -/
theorem positive_dvd_iff (N D : ℤ) (hN : 0 < N) :
    (∃ k : ℕ, 0 < k ∧ (N : ℚ) / D = k) ↔ 0 < D ∧ D ∣ N := by
  constructor
  · rintro ⟨k, hk, he⟩
    have hD : (0 : ℚ) < D := by
      by_contra! hn
      have hs := div_nonpos_of_nonneg_of_nonpos (show (0 : ℚ) ≤ N by exact_mod_cast hN.le) hn
      rw [he] at hs
      exact hk.not_ge (by exact_mod_cast hs)
    have h : (N : ℚ) = D * (k : ℚ) := by rw [mul_comm]; exact (div_eq_iff hD.ne').mp he
    exact ⟨by exact_mod_cast hD, k, by exact_mod_cast h⟩
  · rintro ⟨hd, k, he⟩
    have hk : 0 < k := (mul_pos_iff_of_pos_left hd).mp (he ▸ hN)
    lift k to ℕ using hk.le
    refine ⟨k, by exact_mod_cast hk, ?_⟩
    apply (div_eq_iff (by exact_mod_cast hd.ne' : (D : ℚ) ≠ 0)).mpr
    rw [mul_comm]
    exact_mod_cast he

theorem quotient_iff (p q : ℕ) (hp : 0 < p) :
    (∃ k : ℕ, 0 < k ∧ ((9 : ℚ)^p - 1) / ((p : ℚ)^2 - 32 * (q : ℚ)^2) = k) ↔
    0 < (p : ℤ)^2 - 32 * (q : ℤ)^2 ∧
      (p : ℤ)^2 - 32 * (q : ℤ)^2 ∣ (9 : ℤ)^p - 1 := by
  have hn : 0 < (9 : ℤ)^p - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) hp.ne')
  have result := positive_dvd_iff ((9 : ℤ)^p - 1) ((p : ℤ)^2 - 32 * (q : ℤ)^2) hn
  push_cast at result
  exact result

theorem solution_integer (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (0 < (p : ℤ)^2 - 32 * (q : ℤ)^2 ∧
      (p : ℤ)^2 - 32 * (q : ℤ)^2 ∣ (9 : ℤ)^p - 1) ↔ p = 17 ∧ q = 3 :=
  (quotient_iff p q hp.pos).symm.trans (solution p q hp hq)

end Jyoya.Problem5
