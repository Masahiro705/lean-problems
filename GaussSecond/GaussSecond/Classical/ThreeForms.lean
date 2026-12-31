import GaussSecond.Classical.Genus
import GaussSecond.Classical.Values
import GaussSecond.Classical.Projection

/-! Article 262 XI. Two complete characters exhaust the bound at determinant pq. -/

namespace GaussSecond.ClassicalProof

private theorem exhausted {α : Type*} [Finite α] (h : Nat.card α ≤ 2)
    (x y z : α) (hne : x ≠ y) : z = x ∨ z = y := by
  classical
  let _ := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card] at h
  by_contra hn
  obtain ⟨hx,hy⟩ := not_or.mp hn
  have hk := (Finset.card_le_univ ({z,x,y} : Finset α)).trans h
  rw [Finset.card_insert_of_notMem (by simp [hx,hy]),
    Finset.card_insert_of_notMem (by simp [hne]),Finset.card_singleton] at hk
  omega

/-- A principal and an opposite pair exhaust the bound on the image. -/
theorem diagonal {α : Type*} [Finite α] (χ : α → ℤˣ × ℤˣ)
    (h : Nat.card (Set.range χ) ≤ 2) (P N H : α)
    (hP : χ P = 1) (h₁ : (↑(χ N).1 : ℤ) = -1) (h₂ : (↑(χ N).2 : ℤ) = -1) :
    (↑(χ H).1 : ℤ) = (↑(χ H).2 : ℤ) := by
  let hx : Set.range χ := ⟨χ P,P,rfl⟩
  let hy : Set.range χ := ⟨χ N,N,rfl⟩
  let hz : Set.range χ := ⟨χ H,H,rfl⟩
  have hne : hx ≠ hy := by
    intro he
    have hev : χ P = χ N := congrArg Subtype.val he
    rw [← hev,hP] at h₁
    change (1 : ℤ) = -1 at h₁
    omega
  rcases exhausted h hx hy hz hne with he|he
  · rw [show χ H = χ P from congrArg Subtype.val he,hP]
    rfl
  · rw [show χ H = χ N from congrArg Subtype.val he,h₁,h₂]

/-- The opposite principal form represents −1 on its first axis. -/
theorem opposite_sign {D : ℤ} [Fact (∀ z : ℤ, z^2 ≠ D)]
    {p : ℕ} [Fact p.Prime] (hp : (p:ℤ) ∣ D) (hd : 0 < D)
    (hm : legendreSym p (-1) = -1) :
    (↑(character p hp (cls (opposite hd))) : ℤ) = -1 := by
  have hn : ¬(p:ℤ) ∣ -1 := dvd_neg.not.mpr
    (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).not_dvd_one
  rw [character_value hp (opposite hd) 1 0 (by simpa [opposite,evalForm] using hn)]
  simpa [opposite,evalForm] using hm

/-- The principal form and its negative fill the two available places.
Read the two characters of (q,0,−p) on the two different coordinate axes. -/
theorem three_forms {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp4 : p%4=3) (hq4 : q%4=3) (hne : p≠q)
    (hm : legendreSym p (-1) = -1) (hn : legendreSym q (-1) = -1) :
    legendreSym p q = -legendreSym q p := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  let D := (p:ℤ)*q
  have hd : 0 < D := mul_pos (Int.natCast_pos.mpr hp.pos) (Int.natCast_pos.mpr hq.pos)
  have h4 : D%4 = 1 := by
    unfold D
    rw [Int.mul_emod,show (p:ℤ)%4=3 by omega,show (q:ℤ)%4=3 by omega]
    decide
  have : Fact (∀ z : ℤ, z^2 ≠ D) := ⟨pair_nonsquare hp hq hne⟩
  have dp : (p:ℤ) ∣ D := dvd_mul_right _ _
  have dq : (q:ℤ) ∣ D := dvd_mul_left _ _
  let χ := (character p dp).prod (character q dq)
  have hbound := pair_limit hp4 hq4 hne rfl h4 dp dq
  let H := mixed hp hq hne
  have he := diagonal χ hbound 1 (cls (opposite hd)) (cls H) (map_one χ)
    (opposite_sign dp hd hm) (opposite_sign dq hd hn)
  change (↑(character p dp (cls H)) : ℤ) = (↑(character q dq (cls H)) : ℤ) at he
  have h1 : ¬ (p:ℤ) ∣ evalForm H.f.a H.f.b H.f.c 1 0 := by
    simpa [H,mixed,evalForm,Int.natCast_dvd_natCast,Nat.prime_dvd_prime_iff_eq hp hq] using hne
  have h2 : ¬ (q:ℤ) ∣ evalForm H.f.a H.f.b H.f.c 0 1 := by
    simpa [H,mixed,evalForm,Int.natCast_dvd_natCast,Nat.prime_dvd_prime_iff_eq hq hp] using hne.symm
  rw [character_value dp H 1 0 h1, character_value dq H 0 1 h2] at he
  have h : legendreSym p q = legendreSym q (-(p:ℤ)) := by simpa [H,mixed,evalForm] using he
  rw [h, ← neg_one_mul (p:ℤ), legendreSym.mul, hn, neg_one_mul]

end GaussSecond.ClassicalProof
