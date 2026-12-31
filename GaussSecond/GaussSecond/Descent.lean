import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Removing powers of two from an exponent of a represented prime power

For a signed prime determinant congruent to 1 modulo 4, a primitive
representation of a square by the principal form descends to a primitive
representation of its square root. The obstruction from the sign in the
indefinite case is removed by a solution of the negative Pell equation.
-/

namespace GaussSecond

/-- Allocate the ramified factors between the two coprime halves.
The remaining cofactors are squares up to the same sign. -/
private theorem splitFactors {A B a b z r : ℤ} (hd : a * b ≠ 0) (hAB : IsCoprime A B)
    (he : A * B = (a * b) * z ^ 2) (ha : a ∣ A) (hb : b ∣ B) (hr : ¬ r ∣ A * B) :
    ∃ u v : ℤ, (a * u ^ 2 - b * v ^ 2) ^ 2 = (A - B) ^ 2 ∧ ¬ r ∣ v := by
  obtain ⟨U, rfl⟩ := ha
  obtain ⟨V, rfl⟩ := hb
  have hUV : U * V = z ^ 2 := mul_left_cancel₀ hd (by rw [← he]; ring)
  have hc : IsCoprime U V :=
    (hAB.of_isCoprime_of_dvd_left (dvd_mul_left _ _)).of_isCoprime_of_dvd_right (dvd_mul_left _ _)
  obtain ⟨u, hu⟩ := Int.sq_of_isCoprime hc hUV
  obtain ⟨v, hv⟩ := Int.sq_of_isCoprime hc.symm ((mul_comm V U).trans hUV)
  have hz : z ≠ 0 := by
    intro h
    apply hr
    rw [he, h, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact dvd_zero _
  refine ⟨u, v, ?_, ?_⟩
  · rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] at hUV ⊢
    · nlinarith [sq_nonneg (u * v), sq_pos_of_ne_zero hz]
    · nlinarith [sq_nonneg (u * v), sq_pos_of_ne_zero hz]
    · ring
  · intro h
    apply hr
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_right
    rcases hv with hv | hv <;> rw [hv]
    · exact dvd_pow h (by decide : 2 ≠ 0)
    · exact dvd_neg.mpr (dvd_pow h (by decide : 2 ≠ 0))

/-- In a primitive representation of an odd square, the two halves of
the difference of squares are integral and coprime. -/
private theorem halfFactors {d : ℤ} (h4 : d % 4 = 1)
    {q : ℕ} (hq : q.Prime) (ho : q ≠ 2) (hqd : ¬ (q : ℤ) ∣ d)
    {x y : ℤ} {k : ℕ} (h : x ^ 2 - d * y ^ 2 = ((q : ℤ) ^ k) ^ 2)
    (hy : ¬ (q : ℤ) ∣ y) :
    ∃ A B z : ℤ, A - B = (q : ℤ) ^ k ∧ A * B = d * z ^ 2 ∧
      IsCoprime A B ∧ ¬ (q : ℤ) ∣ A * B := by
  set m := (q : ℤ) ^ k with hm
  have hmo : m % 2 = 1 :=
    Int.odd_iff.mp ((Int.odd_coe_nat q).mpr (hq.odd_of_ne_two ho)).pow
  have hmod := congrArg (· % 4) h
  rw [Int.sub_emod, Int.mul_emod d, h4, one_mul, Int.emod_emod,
    Int.sq_emod_four, Int.sq_emod_four, Int.sq_emod_four, hmo] at hmod
  have hx : x % 2 = 1 := by omega
  obtain ⟨z, hz⟩ : 2 ∣ y := by omega
  obtain ⟨A, hA⟩ : 2 ∣ x + m := by omega
  obtain ⟨B, hB⟩ : 2 ∣ x - m := by omega
  have hab : A - B = m := by omega
  have hprod : A * B = d * z ^ 2 := by
    have hx' : x = A + B := by omega
    rw [hx', hz, ← hab] at h
    linarith
  have hnd : ¬ (q : ℤ) ∣ A * B := by
    rw [hprod]
    intro heq
    exact hy (hz.symm ▸ dvd_mul_of_dvd_right
      (Int.Prime.dvd_pow' hq ((Int.Prime.dvd_mul' hq heq).resolve_left hqd)) 2)
  have hc : IsCoprime A B := by
    have hdq : ¬ (q : ℤ) ∣ B := fun hb => hnd (dvd_mul_of_dvd_right hb _)
    have H : IsCoprime m B := (Nat.prime_iff_prime_int.mp hq).irreducible.coprime_iff_not_dvd.mpr hdq |>.pow_left
    have heq : A = m + (1 : ℤ) * B := by omega
    rw [heq]
    exact H.add_mul_right_left 1
  exact ⟨A, B, z, hab, hprod, hc, hnd⟩

/-- For a signed prime, one half carries the whole determinant. -/
private theorem halfPower {d : ℤ} (hd : Prime d) (h4 : d % 4 = 1)
    {q : ℕ} (hq : q.Prime) (ho : q ≠ 2) (hqd : ¬ (q : ℤ) ∣ d)
    {x y : ℤ} {k : ℕ} (h : x ^ 2 - d * y ^ 2 = ((q : ℤ) ^ k) ^ 2)
    (hy : ¬ (q : ℤ) ∣ y) :
    ∃ u v : ℤ, (u ^ 2 - d * v ^ 2) ^ 2 = ((q : ℤ) ^ k) ^ 2 ∧ ¬ (q : ℤ) ∣ v := by
  obtain ⟨A, B, z, hab, hprod, hc, hnd⟩ := halfFactors h4 hq ho hqd h hy
  have lift : ∀ {X Y : ℤ}, IsCoprime X Y → X * Y = d * z ^ 2 →
      ¬ (q : ℤ) ∣ X * Y → d ∣ Y →
      ∃ u v : ℤ, (u ^ 2 - d * v ^ 2) ^ 2 = (X - Y) ^ 2 ∧ ¬ (q : ℤ) ∣ v := by
    intro X Y hXY he hr hdY
    simpa only [one_mul] using splitFactors
      (show (1 : ℤ) * d ≠ 0 by simpa only [one_mul] using hd.ne_zero)
      hXY (by simpa only [one_mul] using he) (one_dvd X) hdY hr
  rcases hd.dvd_or_dvd (show d ∣ A * B by rw [hprod]; exact dvd_mul_right _ _) with hda | hdb
  · rw [mul_comm A B] at hprod hnd
    rw [← hab, show (A - B)^2 = (B - A)^2 by ring]
    exact lift hc.symm hprod hnd hda
  · rw [← hab]
    exact lift hc hprod hnd hdb

/-- A negative unit interchanges the two signs of a represented power,
preserving primitivity at q. -/
private theorem adjustSign {q : ℕ} (hq : q.Prime) {k : ℕ} (hk : 0 < k)
    {d : ℤ} (hu : 0 < d → ∃ a b : ℤ, a ^ 2 - d * b ^ 2 = -1)
    {u v : ℤ} (he : (u ^ 2 - d * v ^ 2) ^ 2 = ((q : ℤ) ^ k) ^ 2)
    (hv : ¬ (q : ℤ) ∣ v) :
    ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = (q : ℤ) ^ k ∧ ¬ (q : ℤ) ∣ y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · exact ⟨u, v, h, hv⟩
  have hd : 0 < d := by
    have hm := pow_pos (show (0 : ℤ) < q by exact_mod_cast hq.pos) k
    by_contra! hd'
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hd' (sq_nonneg v)]
  obtain ⟨a, b, hab⟩ := hu hd
  let x := u * a + d * v * b
  let y := u * b + v * a
  have hxy : x ^ 2 - d * y ^ 2 = (q : ℤ) ^ k := by
    calc
      _ = (u ^ 2 - d * v ^ 2) * (a ^ 2 - d * b ^ 2) := by dsimp [x, y]; ring
      _ = _ := by rw [h, hab]; ring
  refine ⟨x, y, hxy, ?_⟩
  intro hy
  have hx : (q : ℤ) ∣ x := by
    apply Int.Prime.dvd_pow' (n := x) (k := 2) hq
    rw [sub_eq_iff_eq_add.mp hxy]
    exact dvd_add (dvd_pow_self _ hk.ne') (dvd_mul_of_dvd_right (dvd_pow hy (by decide : 2 ≠ 0)) _)
  apply hv
  have hv' : v = x * b - y * a := by
    dsimp [x, y]
    linear_combination v * hab
  rw [hv']
  exact dvd_sub (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _)

/-- A nonzero element of a field is a square if an odd power is square. -/
private theorem odd_power {p : ℕ} [Fact p.Prime] {t : ZMod p} {n : ℕ} (hn : Odd n)
    {x : ZMod p} (he : x ^ 2 = t ^ n) : IsSquare t := by
  by_cases ht : t = 0
  · exact ht.symm ▸ (show IsSquare (0 : ZMod p) from ⟨0, by simp⟩)
  obtain ⟨j, rfl⟩ := hn
  rw [isSquare_iff_exists_sq]
  refine ⟨x / t ^ j, ?_⟩
  rw [div_pow, eq_div_iff (pow_ne_zero _ (pow_ne_zero _ ht)), he, pow_add, pow_one,
    mul_comm 2 j, pow_mul, mul_comm]

/-- For a signed prime determinant d congruent to 1 (mod 4), a primitive
representation of a power of q by the principal form forces q to be a
square modulo the ramified prime p. -/
theorem descent {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hq : q ≠ 2) (hne : p ≠ q) {d : ℤ}
    (hd : d = (p : ℤ) ∨ d = -(p : ℤ)) (h4 : d % 4 = 1)
    (hu : d = (p : ℤ) → ∃ u v : ℤ, u ^ 2 - d * v ^ 2 = -1)
    {n : ℕ} (hn : 0 < n) {x y : ℤ} (hnorm : x ^ 2 - d * y ^ 2 = (q : ℤ) ^ n)
    (hy : ¬ (q : ℤ) ∣ y) : IsSquare (q : ZMod p) := by
  have hp' : p.Prime := Fact.out
  have hq' : q.Prime := Fact.out
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
    · have hk : 0 < k := by omega
      have hd' : Prime d := by
        rw [Int.prime_iff_natAbs_prime]
        rcases hd with rfl | rfl <;> simpa using hp'
      have hqd : ¬ (q : ℤ) ∣ d := by
        have hnp : ¬ (q : ℤ) ∣ (p : ℤ) := by
          rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hq' hp']
          exact hne.symm
        rcases hd with rfl | rfl
        · exact hnp
        · exact fun h => hnp (dvd_neg.mp h)
      rw [← two_mul k, mul_comm 2 k, pow_mul] at hnorm
      obtain ⟨u, v, he, hv⟩ := halfPower hd' h4 hq' hq hqd hnorm hy
      have hu' : 0 < d → ∃ a b : ℤ, a ^ 2 - d * b ^ 2 = -1 := by
        intro hpos
        exact hu (hd.resolve_right (by omega))
      obtain ⟨a, b, he', hb⟩ := adjustSign hq' hk hu' he hv
      exact ih k (by omega) hk he' hb
    · apply odd_power hodd (x := (x : ZMod p))
      have hZ := congrArg (Int.castRingHom (ZMod p)) hnorm
      have hd0 : (d : ZMod p) = 0 := by
        rcases hd with rfl | rfl <;> simp
      simpa [hd0] using hZ


/-- A primitive square represented with determinant pq descends to a
primitive value of one of the diagonal forms (a,0,−b) with ab = pq. -/
theorem split_two {p q r : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hp4 : p % 4 = 3) (hq4 : q % 4 = 3)
    (hr : r ≠ 2) (hrp : r ≠ p) (hrq : r ≠ q)
    {k : ℕ} {x y : ℤ} (h : x ^ 2 - ((p : ℤ) * q) * y ^ 2 = (r : ℤ) ^ (2 * k))
    (hy : ¬ (r : ℤ) ∣ y) :
    ∃ a b : ℕ, a * b = p * q ∧ ∃ u v : ℤ, (a : ℤ) * u ^ 2 - (b : ℤ) * v ^ 2 = (r : ℤ) ^ k ∧
      (¬ (r : ℤ) ∣ u ∨ ¬ (r : ℤ) ∣ v) := by
  have hp' : p.Prime := Fact.out
  have hq' : q.Prime := Fact.out
  have hr' : r.Prime := Fact.out
  have h4 : ((p : ℤ) * q) % 4 = 1 := by
    rw [Int.mul_emod, show (p : ℤ) % 4 = 3 by omega, show (q : ℤ) % 4 = 3 by omega]
    decide
  have hrd : ¬ (r : ℤ) ∣ (p : ℤ) * q := by
    rw [← Int.natCast_mul, Int.natCast_dvd_natCast, hr'.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hr' hp', Nat.prime_dvd_prime_iff_eq hr' hq']
    exact not_or.mpr ⟨hrp, hrq⟩
  rw [mul_comm 2 k, pow_mul] at h
  obtain ⟨A, B, z, hab, hprod, hc, hnd⟩ := halfFactors h4 hr' hr hrd h hy
  have H : p * q ∣ A.natAbs * B.natAbs := by
    rw [← Int.natAbs_mul, ← Int.natCast_dvd, Int.natCast_mul, hprod]
    exact dvd_mul_right _ _
  obtain ⟨a, b, ha, hb, hd⟩ := exists_dvd_and_dvd_of_dvd_mul H
  have heq : (a : ℤ) * b = (p : ℤ) * q := by exact_mod_cast hd.symm
  have hne : (a : ℤ) * b ≠ 0 := by
    rw [heq]
    exact_mod_cast mul_ne_zero hp'.ne_zero hq'.ne_zero
  rw [← heq] at hprod
  obtain ⟨u, v, hsq, hv⟩ := splitFactors hne hc hprod
      (Int.natCast_dvd.mpr ha) (Int.natCast_dvd.mpr hb) hnd
  rw [hab] at hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
  · exact ⟨a, b, hd.symm, u, v, he, Or.inr hv⟩
  · exact ⟨b, a, (mul_comm b a).trans hd.symm, v, u, by linarith, Or.inl hv⟩

end GaussSecond
