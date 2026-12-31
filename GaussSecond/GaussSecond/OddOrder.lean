import GaussSecond.Descent
import GaussSecond.Pair

/-!
# Odd order up to sign for determinant p q

For p and q congruent to 3 modulo 4, a primitive representation of an
even power can only bear the positive sign. Splitting that power and
reducing the resulting diagonal form therefore halves the exponent,
retaining primitivity and allowing either sign for the new value.
-/

namespace GaussSecond

/-- The negative of an even power of r cannot be represented, since
division by the half power modulo p would give a square root of −1. -/
private theorem no_negative_even {p q r : ℕ} [Fact p.Prime] [Fact r.Prime]
    (hrp : r ≠ p) (hneg : ¬ IsSquare (-1 : ZMod p)) {k : ℕ} {x y : ℤ} :
    x ^ 2 - (p : ℤ) * q * y ^ 2 ≠ -((r : ℤ) ^ (2 * k)) := by
  intro he
  have hp : p.Prime := Fact.out
  have hr : r.Prime := Fact.out
  have hr0 : (r : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp hr]
    exact hrp.symm
  rw [mul_comm 2 k, pow_mul] at he
  have he' : (x : ZMod p) ^ 2 = -(((r : ZMod p) ^ k) ^ 2) := by
    simpa using congrArg (Int.castRingHom (ZMod p)) he
  apply hneg
  rw [isSquare_iff_exists_sq]
  refine ⟨(x : ZMod p) / (r : ZMod p) ^ k, ?_⟩
  rw [div_pow, eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hr0)), he', neg_one_mul]

/-- An odd power of r is represented by the principal form or its negative. -/
theorem odd_order {p q r : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hp4 : p % 4 = 3) (hq4 : q % 4 = 3) (hne : p ≠ q)
    (hr : r ≠ 2) (hrp : r ≠ p) (hrq : r ≠ q) (hneg : ¬ IsSquare (-1 : ZMod p))
    {n : ℕ} (hn : 0 < n) {x y : ℤ}
    (h : x ^ 2 - (p : ℤ) * q * y ^ 2 = (r : ℤ) ^ n ∨
      x ^ 2 - (p : ℤ) * q * y ^ 2 = -((r : ℤ) ^ n)) (hy : ¬ (r : ℤ) ∣ y) :
    ∃ m : ℕ, Odd m ∧ ∃ u v : ℤ, (u ^ 2 - (p : ℤ) * q * v ^ 2 = (r : ℤ) ^ m ∨
      u ^ 2 - (p : ℤ) * q * v ^ 2 = -((r : ℤ) ^ m)) := by
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
    · have hk : 0 < k := by omega
      rw [← two_mul k] at h
      have hpos := h.resolve_right (no_negative_even hrp hneg)
      obtain ⟨a, b, hab, s, t, hst, hprim⟩ := split_two hp4 hq4 hr hrp hrq hpos hy
      obtain ⟨u, v, e, prim⟩ := diagonal_pair Fact.out Fact.out hne hp4 hq4 hneg hab s t
      have huv : u ^ 2 - (p : ℤ) * q * v ^ 2 = (r : ℤ) ^ k ∨
          u ^ 2 - (p : ℤ) * q * v ^ 2 = -((r : ℤ) ^ k) := by
        rw [hst] at e
        exact e.imp Eq.symm (fun h => by rw [h, neg_neg])
      refine ih k (by omega) hk huv ?_
      intro hv
      apply (prim r hprim).resolve_right (not_not.mpr hv)
      apply Int.Prime.dvd_pow' (n := u) (k := 2) Fact.out
      have hdiv : (r : ℤ) ∣ u ^ 2 - (p : ℤ) * q * v ^ 2 := by
        rcases huv with h | h <;> rw [h]
        · exact dvd_pow_self _ hk.ne'
        · exact dvd_neg.mpr (dvd_pow_self _ hk.ne')
      have hv' := dvd_mul_of_dvd_right (dvd_pow hv (by decide : 2 ≠ 0)) ((p : ℤ) * q)
      simpa using dvd_add hdiv hv'
    · exact ⟨n, hodd, x, y, h⟩

end GaussSecond
