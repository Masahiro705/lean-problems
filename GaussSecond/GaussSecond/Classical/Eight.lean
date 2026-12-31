import GaussSecond.Classical.Prime

/-!
# Art. 262 III and VII via the character of the first axis

A determinant congruent to one modulo eight is a square modulo eight.
Choose between 1 and 3 as a root so that the other coefficient is odd.
This is enough for primitivity, with no restriction on its sign.
-/
namespace GaussSecond.ClassicalProof

private theorem leading_eight {D : ℤ} (h : D%8=1) :
    ∃ F : Primitive D, evalForm F.f.a F.f.b F.f.c 1 0 = 8 := by
  rcases show D%16=1 ∨ D%16=9 by omega with hD|hD
  · let c := (9-D)/8
    let i := (1-c)/2
    refine ⟨⟨⟨8,3,c⟩,?_,⟨i,-i,1,?_⟩,fun _ => by change (0:ℤ) < 8; decide⟩,by simp [evalForm]⟩
    · change (3:ℤ)^2-8*c = D
      unfold c; norm_num; omega
    · change 8*i + 2*3*(-i) + c*1=1
      unfold i c; omega
  · let c := (1-D)/8
    let j := (1-c)/2
    refine ⟨⟨⟨8,1,c⟩,?_,⟨0,j,1,?_⟩,fun _ => by change (0:ℤ) < 8; decide⟩,by simp [evalForm]⟩
    · change (1:ℤ)^2-8*c = D
      unfold c; norm_num; omega
    · change 8*0 + 2*1*j + c*1=1
      unfold j c; omega

/-- The character at 8 is principal for the signed determinant D. -/
theorem two_positive {p : ℕ} [Fact p.Prime] (hp8 : p%8=1 ∨ p%8=7) :
    legendreSym p 2 = 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨D,hs,hD⟩ : ∃ D : ℤ, (D=(p:ℤ) ∨ D = -(p:ℤ)) ∧ D%8 = 1 := by
    rcases hp8 with h|h
    · exact ⟨p,Or.inl rfl,by omega⟩
    · exact ⟨-(p:ℤ),Or.inr rfl,by omega⟩
  have h₂ : ¬ (p:ℤ) ∣ 2 := by
    intro h
    have := Int.le_of_dvd (by decide : 0 < (2:ℤ)) h
    have := hp.two_le
    omega
  have h₈ : ¬ (p:ℤ) ∣ 8 := by
    rw [show (8:ℤ) = 2^3 by decide]
    exact fun h => h₂ ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h)
  obtain ⟨F,hF⟩ := leading_eight hD
  have h := prime_character hs (by omega) F 1 0 (by rw [hF]; exact h₈)
  have hn : ((2:ℤ) : ZMod p) ≠ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr h₂
  rw [hF, show (8:ℤ) = 2*2^2 by decide, legendreSym.mul,
    legendreSym.sq_one' p hn, mul_one] at h
  exact h

end GaussSecond.ClassicalProof
