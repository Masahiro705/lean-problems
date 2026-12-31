import GaussSecond.Classical.Complete

/-!
# Art. 261 read on specified components

The image of any projection is a quotient of the actual set of complete
characters. Thus the estimate used in art. 262 is obtained by forgetting
coordinates in the general theorem, including the dyadic coordinates.
-/
namespace GaussSecond.ClassicalProof

variable {D : ℤ} [hd : Fact (∀ z : ℤ, z^2 ≠ D)]

theorem projection_limit {A : Type*} (f : CharacterVector D → A) :
    2 * Nat.card (Set.range fun C => f (completeCharacter D C)) ≤ characterCount D := by
  let g : Set.range (completeCharacter D) → Set.range (fun C => f (completeCharacter D C)) :=
    fun x => ⟨f x.val, by obtain ⟨v,e⟩ := x.property; exact ⟨v,congrArg f e⟩⟩
  have hs : Function.Surjective g := by
    rintro ⟨_,v,rfl⟩
    exact ⟨⟨completeCharacter D v,v,rfl⟩,rfl⟩
  have h := complete_limit (D:=D)
  have hn : D ≠ 0 := by simpa [ne_comm] using hd.out 0
  rw [character_vector_card hn] at h
  exact (Nat.mul_le_mul_left 2 (Nat.card_le_card_of_surjective g hs)).trans h

private def place {p : ℕ} [Fact p.Prime] (hp : (p:ℤ) ∣ D) (ho : p ≠ 2)
    (hn : D ≠ 0) : ↥(oddPlaces D) :=
  ⟨p, Finset.mem_erase.mpr ⟨ho, Nat.mem_primeFactors.mpr
    ⟨Fact.out, Int.natCast_dvd.mp hp, Int.natAbs_ne_zero.mpr hn⟩⟩⟩

/-- Only the principal sign can occur for a signed prime determinant. -/
theorem prime_limit {p : ℕ} [Fact p.Prime] (hs : D=(p:ℤ) ∨ D = -(p:ℤ)) (h4 : D%4=1)
    (hp : (p:ℤ) ∣ D) : Nat.card (Set.range (character p hp)) ≤ 1 := by
  have he : D.natAbs=p := by omega
  have h : 2 * Nat.card (Set.range (character p hp)) ≤ characterCount D :=
    projection_limit (D:=D) fun v => v.1 (place hp (by omega) (by omega))
  unfold characterCount at h
  rw [he,(Fact.out : p.Prime).primeFactors,Finset.card_singleton,
    ite_eq_right (by omega : ¬(D%4=3 ∨ 8∣D))] at h
  omega

/-- XI. Projections to p and q together give at most two pairs of signs. -/
theorem pair_limit {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp4 : p%4=3) (hq4 : q%4=3)
    (hne : p≠q) (hD : D = (p:ℤ)*q) (h4 : D%4=1) (dp : (p:ℤ) ∣ D) (dq : (q:ℤ) ∣ D) :
    Nat.card (Set.range ((character p dp).prod (character q dq))) ≤ 2 := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hc := (Nat.coprime_primes hp hq).mpr hne
  have he : D.natAbs=p*q := by rw [hD,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  have h : 2 * Nat.card (Set.range ((character p dp).prod (character q dq))) ≤
      characterCount D :=
    projection_limit (D:=D) fun v =>
      (v.1 (place dp (by omega) (by omega)),v.1 (place dq (by omega) (by omega)))
  unfold characterCount at h
  rw [he,Nat.primeFactors_mul hp.ne_zero hq.ne_zero,
    Finset.card_union_of_disjoint hc.disjoint_primeFactors,hp.primeFactors,hq.primeFactors,
    Finset.card_singleton,Finset.card_singleton,ite_eq_right (by omega : ¬(D%4=3 ∨ 8∣D))] at h
  omega

end GaussSecond.ClassicalProof
