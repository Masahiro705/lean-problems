import GaussSecond.Classical.Prime
import GaussSecond.Classical.Dyadic
import GaussSecond.Classical.ThreeForms

/-!
# Disquisitiones arithmeticae, art. 262 VIII–XI

Write p* for p or −p according as p is 1 or 3 modulo 4. The implication
for an odd composite modulus goes in one direction only. At two primes
the implication can be reversed if one is 1 mod 4. The remaining case
requires the complete characters for the new determinant pq.
-/

namespace GaussSecond.ClassicalProof

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

def signedPrime (p : ℕ) : ℤ := if p%4 = 1 then (p:ℤ) else -(p:ℤ)

private lemma residues (hp : p ≠ 2) : p%4 = 1 ∨ p%4 = 3 := by
  have := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  omega

/-- VIII and IX. From a root modulo an odd M, take the form
(M,B,(B²−p*)/M). Its first character is that of the principal form. -/
theorem one_way (hp : p ≠ 2) {M : ℕ} (hM : ¬ 2 ∣ M) (h : ¬ p ∣ M)
    (hs : IsSquare (signedPrime p : ZMod M)) : legendreSym p M = 1 := by
  refine signed_leading (D:=signedPrime p) ?_ ?_ hM h hs
  · unfold signedPrime
    split <;> simp
  · have := residues hp
    unfold signedPrime
    split <;> omega

private lemma cast_ne (hne : p ≠ q) : ((q:ℤ) : ZMod p) ≠ 0 := by
  rw [Int.cast_natCast]
  exact prime_cast_ne_zero Fact.out Fact.out hne

private theorem forward (hp : p ≠ 2) (hq : q ≠ 2) (hne : p ≠ q)
    (h : legendreSym q (signedPrime p) = 1) : legendreSym p q = 1 := by
  have h0 : (signedPrime p : ZMod q) ≠ 0 := by
    unfold signedPrime
    split
    · exact cast_ne hne.symm
    · rw [Int.cast_neg, neg_ne_zero]
      exact cast_ne hne.symm
  apply one_way hp _ _ ((legendreSym.eq_one_iff q h0).mp h)
  · rwa [Nat.prime_dvd_prime_iff_eq Nat.prime_two (Fact.out : q.Prime), eq_comm]
  · rwa [Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : q.Prime)]

/-- X and the first case of XI. Reverse the implication using the sign of
−1 modulo p. The remaining possibility is decided by the two nonzero signs. -/
theorem first_one (hp4 : p%4 = 1) (hq : q ≠ 2) (hne : p ≠ q) :
    legendreSym q p = legendreSym p q := by
  have hp : p ≠ 2 := by omega
  have toP : legendreSym q p = 1 → legendreSym p q = 1 := by
    intro h
    apply forward hp hq hne
    simpa [signedPrime, hp4] using h
  have toQ : legendreSym p q = 1 → legendreSym q p = 1 := by
    intro h
    apply forward hq hp hne.symm
    unfold signedPrime
    split
    · exact h
    · rw [← neg_one_mul (q:ℤ), legendreSym.mul, minus_one_of_one hp4, one_mul, h]
  rcases legendreSym.eq_one_or_neg_one q (cast_ne hne.symm) with h|h
  · exact h.trans (toP h).symm
  rcases legendreSym.eq_one_or_neg_one p (cast_ne hne) with k|k
  · exact (toQ k).trans k.symm
  · exact h.trans k.symm

/-- Art. 262 I, in character notation. The genus restriction at D = −1
excludes a square root at every modulus congruent to 3 modulo 4. -/
theorem minus_one_of_three (hp : p%4=3) : legendreSym p (-1) = -1 := by
  apply (legendreSym.eq_neg_one_iff p).mpr
  intro hs
  have := minus_one_congruence (M:=p) (by omega) (by simpa using hs)
  omega

/-- Reciprocity in the signed-prime formulation of VIII–XI. -/
theorem signed_reciprocity (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q (signedPrime p) = legendreSym p q := by
  rcases residues hp with h|h
  · simpa [signedPrime, h] using first_one h hq hpq
  rw [signedPrime, ite_eq_right (by omega), ← neg_one_mul (p:ℤ), legendreSym.mul]
  rcases residues hq with k|k
  · rw [minus_one_of_one k, one_mul, first_one k hp hpq.symm]
  · have he := three_forms h k hpq (minus_one_of_three h) (minus_one_of_three k)
    rw [minus_one_of_three k, neg_one_mul, he]

/-- Gauss's second proof via the general proper class group and art. 261. -/
theorem quadratic_reciprocity (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1 : ℤ) ^ (p / 2 * (q / 2)) := by
  have hs := signed_reciprocity hp hq hpq
  have hsq := legendreSym.sq_one q (cast_ne hpq.symm)
  rw [← hs]
  rcases residues hp with h|h
  · have he : Even (p/2) := Nat.even_iff.mpr (by omega)
    rw [signedPrime, ite_eq_left h, ← sq, hsq, (he.mul_right _).neg_one_pow]
  rw [signedPrime, ite_eq_right (by omega), ← neg_one_mul (p:ℤ), legendreSym.mul,
    mul_left_comm, ← sq, hsq, mul_one]
  rcases residues hq with k|k
  · have he : Even (q/2) := Nat.even_iff.mpr (by omega)
    rw [minus_one_of_one k, (he.mul_left _).neg_one_pow]
  · have h₁ : Odd (p/2) := Nat.odd_iff.mpr (by omega)
    have h₂ : Odd (q/2) := Nat.odd_iff.mpr (by omega)
    rw [minus_one_of_three k, (h₁.mul h₂).neg_one_pow]

end GaussSecond.ClassicalProof
