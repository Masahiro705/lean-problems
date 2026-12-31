import GaussSecond.Classical.Group

/-!
# The forms of article 262

An odd modulus coprime to the determinant and admitting a square root
of it becomes the leading coefficient of a properly primitive form.
For the determinant pq the opposite and mixed forms read off two more
character pairs alongside the principal pair.
-/

namespace GaussSecond.ClassicalProof

/-- The root condition gives an integral third coefficient. Primitivity
follows because any prime dividing both M and 2b would also divide D. -/
theorem of_root {D : ℤ} {M : ℕ} (hm : ¬ 2 ∣ M) (hc : IsCoprime (M:ℤ) D)
    {b : ℤ} (hb : (M:ℤ) ∣ b^2-D) : ∃ F : Primitive D, F.f.a = M := by
  obtain ⟨c,he⟩ := hb
  refine ⟨⟨⟨M,b,c⟩,?_,?_,?_⟩,rfl⟩
  · change b^2 - (M:ℤ)*c = D
    omega
  · apply coeff_primitive
    rintro p hp ⟨hM,h2b,_⟩
    have P := Nat.prime_iff_prime_int.mp hp
    have h2 : ¬ (p:ℤ) ∣ 2 := by
      intro h
      have ht : p ∣ 2 := by exact_mod_cast h
      have ep := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ht
      exact hm (ep ▸ Int.natCast_dvd_natCast.mp hM)
    have hpb := (P.dvd_or_dvd h2b).resolve_left h2
    have hD : (p:ℤ) ∣ D := by
      rw [show D = b^2-(M:ℤ)*c by omega]
      exact dvd_sub (dvd_pow hpb (by decide : 2 ≠ 0)) (dvd_mul_of_dvd_left hM c)
    obtain ⟨u,v,huv⟩ := hc
    exact P.not_dvd_one (huv ▸ dvd_add (dvd_mul_of_dvd_right hM u) (dvd_mul_of_dvd_right hD v))
  · intro _
    change (0:ℤ) < M
    omega

theorem signed_nonsquare {p : ℕ} (hp : p.Prime) {D : ℤ} (hs : D=(p:ℤ) ∨ D=-(p:ℤ)) :
    ∀ z : ℤ, z^2 ≠ D := by
  intro z hz
  rcases hs with rfl|rfl
  · exact (Nat.prime_iff_prime_int.mp hp).not_isSquare ⟨z,hz.symm.trans (sq z)⟩
  · have := hp.pos
    have := sq_nonneg z
    omega

theorem pair_nonsquare {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) :
    ∀ z : ℤ, z^2 ≠ (p:ℤ)*q := by
  intro z hz
  have P := Nat.prime_iff_prime_int.mp hp
  have hd : (p:ℤ) ∣ z^2 := hz.symm ▸ dvd_mul_right _ _
  obtain ⟨t,rfl⟩ := P.dvd_of_dvd_pow hd
  have hdiv : (p:ℤ) ∣ (q:ℤ) := by
    refine ⟨t^2,mul_left_cancel₀ P.ne_zero ?_⟩
    linear_combination -hz
  rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hp hq] at hdiv
  exact hne hdiv

/-- The negative of the principal form is admissible for positive D. -/
def opposite {D : ℤ} (hd : 0 < D) : Primitive D where
  f := ⟨-1,0,D⟩
  disc := by simp [Form.disc]
  prim := ⟨-1,0,0,by simp⟩
  pos := fun h => (not_lt_of_ge hd.le h).elim

/-- The mixed form (q,0,−p), used in the last case of reciprocity. -/
def mixed {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) :
    Primitive ((p:ℤ)*q) where
  f := ⟨q,0,-p⟩
  disc := by simp [Form.disc,mul_comm]
  prim := by
    obtain ⟨i,j,h⟩ := ((Nat.coprime_primes hp hq).mpr hne).isCoprime
    refine ⟨j,0,-i,?_⟩
    dsimp
    linear_combination h
  pos := fun _ => Int.natCast_pos.mpr hq.pos

end GaussSecond.ClassicalProof
