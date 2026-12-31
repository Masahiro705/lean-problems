import GaussSecond.One
import GaussSecond.Small
import GaussSecond.OddOrder

/-!
# The two characters for determinant p q

For distinct primes p and q congruent to 3 modulo 4, the principal
form and its negative give the two possible pairs of characters.
An odd power retains both characters, so the signs at p and q agree
for every odd positive leading coefficient prime to the determinant.
-/

namespace GaussSecond

/-- The obstruction for −1 from the small determinant calculation. -/
theorem minus_one_of_three {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    legendreSym p (-1) = -1 := by
  apply (legendreSym.eq_neg_one_iff p).mpr
  simpa using (show ¬ IsSquare (-1 : ZMod p) from fun h => neg_one_necessary h hp)

/-- Reading the character of r from a square congruent to a signed odd power. -/
private theorem signed_character {p r : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (hr : (r : ZMod p) ≠ 0) {m : ℕ} (hm : Odd m) {s : ℤ} (hs : s = 1 ∨ s = -1)
    {x : ZMod p} (he : x ^ 2 = (s : ZMod p) * (r : ZMod p) ^ m) :
    legendreSym p r = s := by
  have hs0 : (s : ZMod p) ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have hsq : legendreSym p (s * (r : ℤ) ^ m) = 1 := by
    apply (legendreSym.eq_one_iff p ?_).mpr
    · push_cast
      exact ⟨x, he.symm.trans (sq x)⟩
    · push_cast
      exact mul_ne_zero hs0 (pow_ne_zero _ hr)
  have hpow : legendreSym p ((r : ℤ) ^ m) = legendreSym p r := by
    obtain ⟨j, rfl⟩ := hm
    have h0 : ((r : ℤ) : ZMod p) ≠ 0 := by simpa using hr
    rw [pow_add, pow_one, mul_comm 2 j, pow_mul, legendreSym.mul,
      legendreSym.sq_one' p (by simpa using pow_ne_zero j h0), one_mul]
  rw [legendreSym.mul, hpow] at hsq
  rcases hs with rfl | rfl
  · simpa using hsq
  · rw [minus_one_of_three hp] at hsq
    linarith

private theorem product_nonsquare {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ∀ z : ℤ, z ^ 2 ≠ (p : ℤ) * q := by
  intro z hz
  have hd : (p : ℤ) ∣ z ^ 2 := hz.symm ▸ dvd_mul_right _ _
  obtain ⟨t, rfl⟩ := Int.Prime.dvd_pow' hp hd
  have hdiv : (p : ℤ) ∣ (q : ℤ) := by
    refine ⟨t ^ 2, mul_left_cancel₀ (Nat.prime_iff_prime_int.mp hp).ne_zero ?_⟩
    linear_combination -hz
  rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hp hq] at hdiv
  exact hne hdiv

/-- The two ramified characters coincide on every odd positive leading
coefficient coprime to p q. -/
theorem genus_two {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp4 : p % 4 = 3) (hq4 : q % 4 = 3) (hne : p ≠ q)
    {a : ℕ} (ha : ¬ 2 ∣ a) (hp : ¬ p ∣ a) (hq : ¬ q ∣ a)
    {B : ℤ} (hb : (a : ℤ) ∣ B ^ 2 - (p : ℤ) * q) : legendreSym p a = legendreSym q a := by
  have hp' : p.Prime := Fact.out
  have hq' : q.Prime := Fact.out
  refine on_factors (fun m => legendreSym p m = legendreSym q m) (by simp)
    (fun m n hm hn => by rw [Nat.cast_mul, legendreSym.mul, legendreSym.mul, hm, hn])
    (fun h => ha (h ▸ dvd_zero _)) ?_
  intro r hr hra
  let : Fact r.Prime := ⟨hr⟩
  have h2 : r ≠ 2 := fun h => ha (h ▸ hra)
  have hrp : r ≠ p := fun h => hp (h ▸ hra)
  have hrq : r ≠ q := fun h => hq (h ▸ hra)
  have hrd : ¬ (r : ℤ) ∣ (p : ℤ) * q := by
    rw [← Int.natCast_mul, Int.natCast_dvd_natCast, hr.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hr hp', Nat.prime_dvd_prime_iff_eq hr hq']
    exact not_or.mpr ⟨hrp, hrq⟩
  obtain ⟨n, hn, x, y, e, prim⟩ := power_principal hr h2
    (product_nonsquare hp' hq' hne) hrd (root_of_dvd hb hra)
  obtain ⟨m, hm, u, v, huv⟩ := odd_order hp4 hq4 hne h2 hrp hrq
    (fun h => neg_one_necessary h hp4) hn (Or.inl e) prim
  obtain ⟨s, hs, he⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      u ^ 2 - (p : ℤ) * q * v ^ 2 = s * (r : ℤ) ^ m := by
    rcases huv with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h, neg_one_mul]⟩
  refine Eq.trans (signed_character hp4 (prime_cast_ne_zero hp' hr hrp.symm) hm hs
    (x := u) ?_) (signed_character hq4 (prime_cast_ne_zero hq' hr hrq.symm) hm hs
    (x := u) ?_).symm
  · simpa using congrArg (Int.castRingHom (ZMod p)) he
  · simpa using congrArg (Int.castRingHom (ZMod q)) he

end GaussSecond
