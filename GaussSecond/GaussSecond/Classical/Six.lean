import GaussSecond.Classical.ThreeForms
import GaussSecond.Classical.Dyadic

/-!
# Article 262 VI, the second argument

At D = 2p the two characters are the one at p and the dyadic sign
with positive residue classes 1 and 3 modulo 8. The opposite principal
form has both signs negative. The same counting argument as in XI
therefore transfers the sign at p on one axis of (p,0,−2) to the
Legendre symbol of −2 on the other axis.
-/
namespace GaussSecond.ClassicalProof

/-- If p ≡ 3 modulo 8 then −2 is a square modulo p. -/
theorem minus_two_positive {p : ℕ} [Fact p.Prime] (hp8 : p%8=3)
    (hneg : legendreSym p (-1) = -1) : IsSquare (-2 : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hne : 2 ≠ p := by omega
  let D : ℤ := ((2:ℕ):ℤ)*p
  have hd : 0 < D := by unfold D; norm_num; omega
  have hD8 : D%8=6 := by unfold D; norm_num; omega
  have : Fact (∀ z : ℤ, z^2 ≠ D) := ⟨pair_nonsquare Nat.prime_two hp hne⟩
  have hcnt : characterCount D = 4 := by
    have he : D.natAbs = 2*p := by
      unfold D
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    have hc := (Nat.coprime_primes Nat.prime_two hp).mpr hne
    unfold characterCount
    rw [he, Nat.primeFactors_mul Nat.prime_two.ne_zero hp.ne_zero,
      Finset.card_union_of_disjoint hc.disjoint_primeFactors,
      Nat.prime_two.primeFactors, hp.primeFactors, Finset.card_singleton,
      Finset.card_singleton, ite_eq_right (by omega : ¬(D%4=3 ∨ 8∣D))]
    decide
  have dp : (p:ℤ) ∣ D := dvd_mul_left _ _
  have dt : Dyadic D 3 := .inr (.inr ⟨rfl,.inr hD8⟩)
  let χ := (character p dp).prod (dyadicCharacter dt)
  have hχ : ∀ x, χ x ^ 2 = 1 :=
    fun x => Prod.ext (character_sq dp x) (dyadicCharacter_sq dt x)
  have hbound : Nat.card (Set.range χ) ≤ 2 := by
    have := genus_limit χ hχ
    omega
  have hm : (↑(dyadicCharacter dt (cls (opposite hd))) : ℤ) = -1 := by
    have hev : evalForm (opposite hd).f.a (opposite hd).f.b (opposite hd).f.c 1 0 = -1 := by
      simp [opposite,evalForm]
    rw [dyadicCharacter_value dt (opposite hd) 1 0 (by rw [hev]; decide),hev]
    decide
  let H := mixed Nat.prime_two hp hne
  have he := diagonal χ hbound 1 (cls (opposite hd)) (cls H) (map_one χ)
    (opposite_sign dp hd hneg) hm
  change (↑(character p dp (cls H)) : ℤ) = (↑(dyadicCharacter dt (cls H)) : ℤ) at he
  have h1 : evalForm H.f.a H.f.b H.f.c 1 0 = p := by simp [H,mixed,evalForm]
  have h2 : evalForm H.f.a H.f.b H.f.c 0 1 = -2 := by simp [H,mixed,evalForm]
  have hn : ¬ (p:ℤ) ∣ -2 := by
    rw [dvd_neg]
    intro h
    have := Int.le_of_dvd (by decide : 0 < (2:ℤ)) h
    omega
  rw [character_value dp H 0 1 (by rw [h2]; exact hn),
    dyadicCharacter_value dt H 1 0 (by rw [h1]; omega),h1,h2,
    show dyadicSign 3 p = 1 by unfold dyadicSign; apply ite_eq_left; omega] at he
  simpa using (legendreSym.eq_one_iff p ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr hn)).mp he

end GaussSecond.ClassicalProof
