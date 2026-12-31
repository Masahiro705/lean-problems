import GaussSecond.Classical.Projection
import GaussSecond.Classical.Genus
import GaussSecond.Classical.Values

/-! The signed-prime case of art. 261, applied to arts. 262 II, VIII and IX. -/
namespace GaussSecond.ClassicalProof

variable {p : ℕ} [Fact p.Prime] {D : ℤ}

theorem prime_character (hs : D=(p:ℤ) ∨ D=-(p:ℤ)) (h4 : D%4=1) (F : Primitive D)
    (x y : ℤ) (h : ¬(p:ℤ) ∣ evalForm F.f.a F.f.b F.f.c x y) :
    legendreSym p (evalForm F.f.a F.f.b F.f.c x y) = 1 := by
  have hp : p.Prime := Fact.out
  have : Fact (∀ z : ℤ, z^2 ≠ D) := ⟨signed_nonsquare hp hs⟩
  have hd : (p:ℤ) ∣ D := by rcases hs with he|he <;> simp [he]
  have hlim := prime_limit hs h4 hd
  rw [← character_value hd F x y h, trivial_of_limit _ hlim, Units.val_one]

/-- II. At positive D = p the opposite of the principal form represents −1. -/
theorem minus_one_of_one (h4 : p%4=1) : legendreSym p (-1) = 1 := by
  have hp := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  let F := opposite (show 0 < (p:ℤ) by omega)
  have hv : evalForm F.f.a F.f.b F.f.c 1 0 = -1 := by simp [F,opposite,evalForm]
  rw [← hv]
  exact prime_character (.inl rfl) (by omega) F 1 0 (by rw [hv,dvd_neg]; exact hp.not_dvd_one)

/-- VIII–IX. The leading coefficient can be an odd composite integer. -/
theorem signed_leading (hs : D=(p:ℤ) ∨ D=-(p:ℤ)) (h4 : D%4=1)
    {N : ℕ} (ho : ¬2 ∣ N) (h : ¬ p ∣ N) (hr : IsSquare (D : ZMod N)) :
    legendreSym p N = 1 := by
  have hu := Int.natCast_dvd_natCast.not.mpr h
  have hc := ((Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).coprime_iff_not_dvd.mpr hu).symm
  have hk : IsCoprime (N:ℤ) D := by
    rcases hs with he|he
    · exact he.symm ▸ hc
    · exact he.symm ▸ hc.neg_right
  obtain ⟨b,hb⟩ := root_int hr
  obtain ⟨F,hF⟩ := of_root ho hk hb
  have hv : evalForm F.f.a F.f.b F.f.c 1 0 = N := by simp [evalForm,hF]
  rw [← hv]
  exact prime_character hs h4 F 1 0 (by rw [hv]; exact hu)

end GaussSecond.ClassicalProof
