import GaussSecond.Character
import GaussSecond.Two

/-!
# Arts. 229, 261 and 262 XI

A complete character for determinant pq has two components. We describe it
via a primitive odd value prime to pq. The two components can subsequently
be read from *different* axes, even if neither axis is prime to pq.
-/

namespace GaussSecond

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

/-- The two individual characters of a single form, evaluated together. -/
def Realized (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (s : ℤ × ℤ) : Prop :=
  ∃ a b c x y : ℤ, b^2 - a*c = (p:ℤ)*q ∧ IsCoprime x y ∧
    ¬ 2 ∣ evalForm a b c x y ∧ ¬ (p:ℤ) ∣ evalForm a b c x y ∧
    ¬ (q:ℤ) ∣ evalForm a b c x y ∧
    s = (legendreSym p (evalForm a b c x y), legendreSym q (evalForm a b c x y))

private theorem character_choices (hp4 : p%4=3) (hq4 : q%4=3) (hne : p ≠ q)
    {s : ℤ × ℤ} (hs : Realized p q s) : s = (1,1) ∨ s = (-1,-1) := by
  obtain ⟨a,b,c,x,y,hd,hxy,h2,hp,hq,rfl⟩ := hs
  let m := evalForm a b c x y
  obtain ⟨B,hB⟩ := represented_root (a:=a) (b:=b) (c:=c) hxy
  rw [hd] at hB
  have ho : ¬2 ∣ m.natAbs := (Int.natCast_dvd (m:=2)).not.mp (by simpa [m] using h2)
  have e := genus_two hp4 hq4 hne ho (Int.natCast_dvd.not.mp hp)
    (Int.natCast_dvd.not.mp hq) (B:=B) (Int.natAbs_dvd.mpr hB)
  have em : legendreSym p m = legendreSym q m := by
    rcases Int.natAbs_eq m with h|h
    · exact (congrArg (legendreSym p) h).trans (e.trans (congrArg (legendreSym q) h.symm))
    · rw [h, ← neg_one_mul (m.natAbs:ℤ), legendreSym.mul, legendreSym.mul,
        minus_one_of_three hp4, minus_one_of_three hq4, e]
  have h0 : (m : ZMod p) ≠ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr hp
  rcases legendreSym.eq_one_or_neg_one p h0 with h|h
  · exact .inl (Prod.ext h (em.symm.trans h))
  · exact .inr (Prod.ext h (em.symm.trans h))

/-- Art. 261, restricted to pq. Among any three realized complete characters
two coincide. No assertion about which pairs occur appears in this bound. -/
theorem at_most_two (hp4 : p%4=3) (hq4 : q%4=3) (hne : p ≠ q)
    {s t u : ℤ × ℤ} (hs : Realized p q s) (ht : Realized p q t) (hu : Realized p q u) :
    s = t ∨ s = u ∨ t = u := by
  rcases character_choices hp4 hq4 hne hs with rfl|rfl <;>
    rcases character_choices hp4 hq4 hne ht with rfl|rfl <;>
    rcases character_choices hp4 hq4 hne hu with rfl|rfl <;> simp

private theorem principal (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    Realized p q (1,1) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hq := (Fact.out : q.Prime).one_lt
  refine ⟨1,0,-((p:ℤ)*q),1,0,by ring,⟨1,0,by ring⟩,?_⟩
  simp [evalForm, Int.natCast_dvd, Nat.dvd_one, hp.ne', hq.ne']

private theorem opposite (hp4 : p%4=3) (hq4 : q%4=3) :
    Realized p q (-1,-1) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hq := (Fact.out : q.Prime).one_lt
  refine ⟨-1,0,(p:ℤ)*q,1,0,by ring,⟨1,0,by ring⟩,?_⟩
  simp [evalForm, Int.natCast_dvd, Nat.dvd_one, hp.ne', hq.ne',
    minus_one_of_three hp4, minus_one_of_three hq4]

/-- Art. 262 XI. Use H(2,1) as the common value for the two characters of
H = (q,0,−p). Then read the first from H(1,0) and the second from H(0,1). -/
theorem mixed_form (hp4 : p%4=3) (hq4 : q%4=3) (hne : p ≠ q) :
    Realized p q (legendreSym p q, legendreSym q (-(p:ℤ))) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hn : ¬(p:ℤ) ∣ (q:ℤ) := by
    rwa [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hp hq]
  have hk : ¬(q:ℤ) ∣ -(p:ℤ) := by
    rw [dvd_neg, Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hq hp]
    exact hne.symm
  have hd : (0:ℤ)^2 - q * (-(p:ℤ)) = (p:ℤ)*q := by ring
  have hv : evalForm q 0 (-p) 2 1 = (q:ℤ)*2^2 - p := by unfold evalForm; ring
  have h1 : ¬ (p:ℤ) ∣ evalForm q 0 (-p) 2 1 := by
    rw [hv, dvd_sub_left (dvd_refl _)]
    intro h
    have h2 := (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h
    have hh := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (h2.resolve_left hn)
    have hle := Int.le_of_dvd (by decide : (0:ℤ)<2) hh
    omega
  have h2 : ¬ (q:ℤ) ∣ evalForm q 0 (-p) 2 1 := by
    rw [hv, dvd_sub_right (dvd_mul_right _ _)]
    simpa using hk
  refine ⟨q,0,-p,2,1,hd,by simp,by rw [hv]; norm_num; omega,h1,h2,?_⟩
  have k1 : ¬ (p:ℤ) ∣ evalForm q 0 (-p) 1 0 := by simpa [evalForm] using hn
  have k2 : ¬ (q:ℤ) ∣ evalForm q 0 (-p) 0 1 := by simpa [evalForm] using hk
  apply Prod.ext
  · simpa [evalForm] using same_character (p:=p) (by rw [hd]; exact dvd_mul_right _ _) k1 h1
  · simpa [evalForm] using same_character (p:=q) (by rw [hd]; exact dvd_mul_left _ _) k2 h2

/-- The two principal signs exhaust the bound, so the third pair is diagonal. -/
theorem both_three (hp4 : p%4=3) (hq4 : q%4=3) (hne : p ≠ q) :
    legendreSym p q = -legendreSym q p := by
  have h := at_most_two hp4 hq4 hne (principal p q) (opposite hp4 hq4)
    (mixed_form hp4 hq4 hne)
  have eq : legendreSym p q = legendreSym q (-(p:ℤ)) := by
    rcases h with h|h|h
    · norm_num at h
    · exact (congrArg Prod.fst h.symm).trans (congrArg Prod.snd h)
    · exact (congrArg Prod.fst h.symm).trans (congrArg Prod.snd h)
  rw [eq, ← neg_one_mul (p:ℤ), legendreSym.mul, minus_one_of_three hq4, neg_one_mul]

end GaussSecond
