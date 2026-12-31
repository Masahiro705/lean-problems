import GaussSecond.Classical.Complete

/-! A complete character tests every admissible individual sign. -/

namespace GaussSecond.ClassicalProof
variable {D : ℤ} [hD : Fact (∀ z : ℤ, z^2 ≠ D)]

/-- If all three dyadic kernels are available, any two determine the third. -/
theorem dyadic_product (h3 : Dyadic D 3) (h5 : Dyadic D 5) (h7 : Dyadic D 7)
    (x : Classes D) :
    dyadicCharacter h3 x = dyadicCharacter h5 x * dyadicCharacter h7 x := by
  obtain ⟨G,rfl⟩ := cls_surj D x
  obtain ⟨F,h,hc⟩ := G.avoid (by decide : (2:ℤ) ≠ 0)
  have ho : ¬2 ∣ evalForm F.f.a F.f.b F.f.c 1 0 := by
    simpa [evalForm] using Int.prime_two.coprime_iff_not_dvd.mp hc.symm
  rw [cls_eq.mpr h]
  apply Units.ext
  rw [Units.val_mul,dyadicCharacter_value h3 F 1 0 ho,dyadicCharacter_value h5 F 1 0 ho,
    dyadicCharacter_value h7 F 1 0 ho]
  let n := evalForm F.f.a F.f.b F.f.c 1 0
  change dyadicSign 3 n = dyadicSign 5 n * dyadicSign 7 n
  change ¬2 ∣ n at ho
  rcases show n%8 = 1 ∨ n%8 = 3 ∨ n%8 = 5 ∨ n%8 = 7 by omega with e|e|e|e <;>
    norm_num [dyadicSign,e]

/-- Equality of sign vectors tests all the individual genus characters,
including the redundant sign when 8 divides the determinant. -/
theorem complete_eq_iff (x y : Classes D) :
    completeCharacter D x = completeCharacter D y ↔
      (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ hp : (p:ℤ) ∣ D,
        character p hp x = character p hp y) ∧
      (∀ (t : ℤ) (ht : Dyadic D t), dyadicCharacter ht x = dyadicCharacter ht y) := by
  constructor
  · intro he
    constructor
    · intro p hp h2 hd
      have hn : D ≠ 0 := by simpa [ne_comm] using hD.out 0
      have hi : p ∈ oddPlaces D := Finset.mem_erase.mpr
        ⟨h2,Nat.mem_primeFactors.mpr ⟨hp.out,Int.natCast_dvd.mp hd,Int.natAbs_ne_zero.mpr hn⟩⟩
      exact congrArg (fun v : CharacterVector D => v.1 ⟨p,hi⟩) he
    · have aux (t : ℤ) (ht : Dyadic D t) (hn : ¬(t = 3 ∧ 8 ∣ D)) :
          dyadicCharacter ht x = dyadicCharacter ht y :=
        congrArg (fun v : CharacterVector D => v.2 ⟨t,mem_dyadicPlaces.mpr ⟨ht,hn⟩⟩) he
      intro t ht
      by_cases h : t = 3 ∧ 8 ∣ D
      · obtain ⟨rfl,h⟩ := h
        have h5 : Dyadic D 5 := by unfold Dyadic; omega
        have h7 : Dyadic D 7 := by unfold Dyadic; omega
        rw [dyadic_product ht h5 h7 x,dyadic_product ht h5 h7 y,
          aux 5 h5 (by omega),aux 7 h7 (by omega)]
      · exact aux t ht h
  · rintro ⟨ho,he⟩
    apply Prod.ext
    · funext p
      have : Fact p.val.Prime := ⟨odd_place_prime p⟩
      exact ho p.val (Finset.mem_erase.mp p.property).1 (odd_place_dvd p)
    · funext t
      exact he t.val (mem_dyadicPlaces.mp t.property).1

end GaussSecond.ClassicalProof
