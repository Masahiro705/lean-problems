import GaussSecond.One

/-!
# Art. 262, III and VII

For the signed determinant `d ≡ 1 (mod 8)`, choose a form (8, B, C)
with C odd and positive. Applying art. 261 to C gives the symbol of 8.
-/
namespace GaussSecond

/-- Choose B equal to 1 or 3 modulo 16. Increasing it by 16p preserves
both its square modulo 16 and its residue modulo p, and makes C positive. -/
private theorem eight_form {p : ℕ} [Fact p.Prime] {d : ℤ}
    (hp : 7 ≤ p) (hd : d = (p:ℤ) ∨ d = -(p:ℤ)) (h8 : d % 8 = 1) :
    ∃ B : ℤ, ∃ C : ℕ, ¬2 ∣ C ∧ B^2 - d = (C:ℤ)*8 ∧ (B : ZMod p) ≠ 0 := by
  have hb0 : ∃ k : ℤ, (k = 1 ∨ k = 3) ∧ (k^2 - d) % 16 = 8 := by
    rcases show d % 16 = 1 ∨ d % 16 = 9 by omega with h|h
    · exact ⟨3, Or.inr rfl, by norm_num; omega⟩
    · exact ⟨1, Or.inl rfl, by norm_num; omega⟩
  obtain ⟨k,hk,hk16⟩ := hb0
  let B : ℤ := k + 16*p
  have he : (B^2 - d) % 16 = 8 := by
    have : B^2 - d = (k^2 - d) + 16*(2*k*p + 16*(p:ℤ)^2) := by unfold B; ring
    rw [this]
    omega
  have hpos : 0 < B^2 - d := by
    have hb : (p:ℤ) ≤ B := by unfold B; omega
    nlinarith [show d ≤ (p:ℤ) by omega, show (7:ℤ) ≤ p by omega]
  let C := ((B^2 - d) / 8).toNat
  refine ⟨B,C, ?_,?_,?_⟩
  · unfold C; omega
  · unfold C; omega
  · have hkn : (k : ZMod p) ≠ 0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd k p).not.mpr
      intro h
      have hnat : p ∣ k.natAbs := Int.natCast_dvd.mp h
      have hle := Nat.le_of_dvd (by omega : 0 < k.natAbs) hnat
      omega
    simpa [B] using hkn

/-- The two affirmative cases for the symbol of 2. -/
theorem two_of_one_seven {p : ℕ} [Fact p.Prime] (hp8 : p%8 = 1 ∨ p%8 = 7) :
    legendreSym p 2 = 1 := by
  have hp : p.Prime := Fact.out
  have h7 : 7 ≤ p := by have := hp.two_le; omega
  obtain ⟨d,hd,h8⟩ : ∃ d : ℤ, (d = (p:ℤ) ∨ d = -(p:ℤ)) ∧ d % 8 = 1 := by
    rcases hp8 with h|h
    · exact ⟨p,Or.inl rfl,by omega⟩
    · exact ⟨-(p:ℤ),Or.inr rfl,by omega⟩
  obtain ⟨B,C,ho,he,hB⟩ := eight_form h7 hd h8
  have hd0 : (d : ZMod p) = 0 := by rcases hd with h|h <;> simp [h]
  have hz : (B : ZMod p)^2 = (((C:ℤ)*8 : ℤ) : ZMod p) := by
    rw [← he, Int.cast_sub, Int.cast_pow, hd0, sub_zero]
  have hne := pow_ne_zero 2 hB
  rw [hz] at hne
  have hc : ¬ p ∣ C := by
    intro h
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr h
    apply hne
    rw [Int.cast_mul, Int.cast_natCast, hh, zero_mul]
  have hgen : legendreSym p C = 1 :=
    genus_one hd (by omega) ho hc (B := B) ⟨8,he⟩
  have hchar := (legendreSym.eq_one_iff p hne).mpr ⟨B, hz.symm.trans (sq _)⟩
  have h2 : ((2:ℤ):ZMod p) ≠ 0 := by
    simpa using prime_cast_ne_zero hp Nat.prime_two (by omega)
  rw [legendreSym.mul, hgen, one_mul, show (8:ℤ) = 2 * 2^2 by decide,
    legendreSym.mul, legendreSym.sq_one' p h2, mul_one] at hchar
  exact hchar

end GaussSecond
