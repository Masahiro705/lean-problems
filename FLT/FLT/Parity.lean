module
public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.RingTheory.Int.Basic

/-! The 2-adic lower bounds for primitive solutions with odd exponent. -/
namespace ATGFLT

/-- For an odd exponent, the power of two dividing the difference of
two odd powers already divides the difference of their bases. -/
private theorem oddPowerTransfer {u v : ℤ} {n : ℕ} (hn : Odd n)
    (hu : ¬ 2 ∣ u) (hv : ¬ 2 ∣ v) (h : (2:ℤ)^n ∣ u^n - v^n) :
    (2:ℤ)^n ∣ u - v := by
  have h₂ : (2:ℤ) ∣ u - v := by omega
  have hn₂ : ¬ (2:ℤ) ∣ (n:ℤ) := by obtain ⟨k, hk⟩ := hn; omega
  rw [pow_dvd_iff_le_emultiplicity, ← emultiplicity_pow_sub_pow_of_prime
    Int.prime_two h₂ hu hn₂, ← pow_dvd_iff_le_emultiplicity]
  exact h

/-- In a primitive triple exactly one base is even. Consequently one of
z - y, z - x or x + y is a positive multiple of 2^p, below z in the first two cases and below 2z in the last. -/
public theorem parityBound {x y z p : ℕ} (hx : 0 < x) (hy : 0 < y) (hp : Odd p)
    (eq : x^p + y^p = z^p) (cop : (x^p).Coprime (y^p)) : 2^p < z ∨ (2 ∣ z ∧ 2^p < 2*z) := by
  have xz : x < z := lt_of_pow_lt_pow_left p (by have := pow_pos hy p; omega)
  have yz : y < z := lt_of_pow_lt_pow_left p (by have := pow_pos hx p; omega)
  have par (a : ℕ) : 2 ∣ a^p ↔ 2 ∣ a := by
    simp only [← even_iff_two_dvd, Nat.even_pow' hp.pos.ne']
  have apart : ¬ (2 ∣ x^p ∧ 2 ∣ y^p) := by
    rintro ⟨h,k⟩
    have := Nat.dvd_gcd h k
    rw [cop.gcd_eq_one] at this
    omega
  have cases : (2 ∣ x ∧ ¬ 2 ∣ y ∧ ¬ 2 ∣ z) ∨ (2 ∣ y ∧ ¬ 2 ∣ x ∧ ¬ 2 ∣ z) ∨
      (2 ∣ z ∧ ¬ 2 ∣ x ∧ ¬ 2 ∣ y) := by
    have px := par x
    have py := par y
    have pz := par z
    omega
  have e : (x:ℤ)^p + (y:ℤ)^p = (z:ℤ)^p := by exact_mod_cast eq
  have main {u v w : ℤ} {b : ℕ} (hu : ¬ 2 ∣ u) (hv : ¬ 2 ∣ v) (hw : 2 ∣ w)
      (h : u^p - v^p = w^p) (h₁ : v < u) (h₂ : u - v < (b:ℤ)) : 2^p < b := by
    have d := oddPowerTransfer (v := v) hp hu hv (h.symm ▸ pow_dvd_pow_of_dvd hw p)
    have le := Int.le_of_dvd (sub_pos.mpr h₁) d
    exact_mod_cast le.trans_lt h₂
  rcases cases with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · left; apply main (u := z) (v := y) (w := x) <;> omega
  · left; apply main (u := z) (v := x) (w := y) <;> omega
  · right; refine ⟨a, ?_⟩
    apply main (u := x) (v := -(y:ℤ)) (w := z) <;> try omega
    rw [hp.neg_pow, sub_neg_eq_add]
    exact e

/-- The ATG inequalities and the two-adic gap are compared at the integer endpoints
128 and 64. No list of exponents, search over bases, or septic test is used. -/
public theorem closeLarge {x y z p : ℕ} (hx : 0 < x) (hy : 0 < y) (ho : Odd p) (hp : 7 ≤ p)
    (eq : x^p + y^p = z^p) (cop : (x^p).Coprime (y^p))
    (h : z^p < 2^47) (he : 2 ∣ z → z^p < 2^40) : False := by
  have low : 128 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  rcases parityBound hx hy ho eq cop with a | ⟨b, a⟩
  · exact h.not_ge (le_trans (by decide : 2^47 ≤ 128^7)
      ((Nat.pow_le_pow_right (by decide) hp).trans (Nat.pow_le_pow_left (by omega) p)))
  · exact (he b).not_ge (le_trans (by decide : 2^40 ≤ 64^7)
      ((Nat.pow_le_pow_right (by decide) hp).trans (Nat.pow_le_pow_left (by omega) p)))
end ATGFLT
