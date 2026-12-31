import GaussSecond.Pell

/-!
# Two possible diagonal classes for the determinant p q

A complementary pair (a,b), a b = p q, defines the diagonal form
a X² − b Y². The change of variables to the principal form or its negative
is explicit and has determinant +1. It consequently preserves primitivity
at every rational prime, even at the two primes of the determinant.
-/

namespace GaussSecond

private def TwoClasses (d a b : ℤ) : Prop :=
  ∃ i j k l : ℤ, i*l - j*k = 1 ∧
    ((∀ x y : ℤ, a*x^2 - b*y^2 = (i*x + j*y)^2 - d*(k*x + l*y)^2) ∨
     (∀ x y : ℤ, a*x^2 - b*y^2 = -((i*x + j*y)^2 - d*(k*x + l*y)^2)))

private theorem twoClasses_of_one {a b s t : ℤ} (h : a*s^2 - b*t^2 = 1) :
    TwoClasses (a*b) a b := by
  refine ⟨a*s, -(b*t), -t, s, ?_, Or.inl ?_⟩
  · linarith
  · intro x y
    calc
      _ = (a*s^2 - b*t^2) * (a*x^2 - b*y^2) := by rw [h, one_mul]
      _ = _ := by ring

private theorem TwoClasses.swap {d a b : ℤ} (h : TwoClasses d a b) :
    TwoClasses d b a := by
  obtain ⟨i,j,k,l,det,eqn⟩ := h
  refine ⟨-j,i,-l,k,by linarith,?_⟩
  rcases eqn with hpos | hneg
  · right
    intro x y
    linarith [hpos y (-x)]
  · left
    intro x y
    linarith [hneg y (-x)]

private theorem decompose_pq {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hab : a*b = p*q) :
    (a = 1 ∧ b = p*q) ∨ (a = p*q ∧ b = 1) ∨ (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
  have hd : p ∣ a*b := hab.symm ▸ dvd_mul_right p q
  rcases hp.dvd_mul.mp hd with hpa | hpb
  · obtain ⟨k,rfl⟩ := hpa
    rw [mul_assoc] at hab
    have hk := Nat.eq_of_mul_eq_mul_left hp.pos hab
    rcases (Nat.dvd_prime hq).mp (show k ∣ q by rw [← hk]; exact dvd_mul_right _ _) with h|h
    · subst k
      simp only [one_mul] at hk
      exact Or.inr (Or.inr (Or.inl ⟨mul_one _,hk⟩))
    · subst k
      exact Or.inr (Or.inl ⟨rfl,Nat.eq_of_mul_eq_mul_left hq.pos (hk.trans (mul_one q).symm)⟩)
  · obtain ⟨k,rfl⟩ := hpb
    rw [mul_left_comm] at hab
    have hk := Nat.eq_of_mul_eq_mul_left hp.pos hab
    rcases (Nat.dvd_prime hq).mp (show k ∣ q by rw [← hk]; exact dvd_mul_left _ _) with h|h
    · subst k
      rw [mul_one] at hk
      exact Or.inr (Or.inr (Or.inr ⟨hk,mul_one _⟩))
    · subst k
      exact Or.inl ⟨Nat.eq_of_mul_eq_mul_right hq.pos (hk.trans (one_mul q).symm),rfl⟩

private theorem reduce_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp4 : p % 4 = 3) (hq4 : q % 4 = 3) (hneg : ¬ IsSquare (-1 : ZMod p))
    {a b : ℕ} (hab : a*b = p*q) :
    TwoClasses ((p:ℤ)*q) a b := by
  have hP : TwoClasses ((p:ℤ)*q) 1 ((p:ℤ)*q) :=
    ⟨1,0,0,1,by decide,Or.inl (by intro x y; ring)⟩
  have hQ : TwoClasses ((p:ℤ)*q) p q := by
    rcases diagonal_pell hp hq hne hp4 hq4 hneg with ⟨s,t,hst⟩ | ⟨s,t,hst⟩
    · exact twoClasses_of_one hst
    · rw [mul_comm]
      exact (twoClasses_of_one hst).swap
  rcases decompose_pq hp hq hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simpa only [Nat.cast_one,Nat.cast_mul] using hP
  · simpa only [Nat.cast_one,Nat.cast_mul] using hP.swap
  · exact hQ
  · exact hQ.swap

/-- Both forms occurring in the upper bound have the same determinant pq.
The matrix works uniformly in x and y, so no primitivity is lost. -/
theorem diagonal_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp4 : p % 4 = 3) (hq4 : q % 4 = 3) (hneg : ¬ IsSquare (-1 : ZMod p))
    {a b : ℕ} (hab : a*b = p*q) (x y : ℤ) :
    ∃ u v : ℤ, ((a:ℤ)*x^2 - (b:ℤ)*y^2 = u^2 - (p:ℤ)*q*v^2 ∨
      (a:ℤ)*x^2 - (b:ℤ)*y^2 = -(u^2 - (p:ℤ)*q*v^2)) ∧
      ∀ r : ℕ, (¬(r:ℤ) ∣ x ∨ ¬(r:ℤ) ∣ y) → (¬(r:ℤ) ∣ u ∨ ¬(r:ℤ) ∣ v) := by
  obtain ⟨i,j,k,l,det,eqn⟩ := reduce_pair hp hq hne hp4 hq4 hneg hab
  let u := i*x + j*y
  let v := k*x + l*y
  refine ⟨u,v,eqn.imp (· x y) (· x y),?_⟩
  intro r hr
  by_contra! huv
  have hx : x = l*u - j*v := by
    dsimp [u,v]
    linear_combination -x * det
  have hy : y = i*v - k*u := by
    dsimp [u,v]
    linear_combination -y * det
  rcases hr with hnx | hny
  · apply hnx
    rw [hx]
    exact dvd_sub (dvd_mul_of_dvd_right huv.1 _) (dvd_mul_of_dvd_right huv.2 _)
  · apply hny
    rw [hy]
    exact dvd_sub (dvd_mul_of_dvd_right huv.2 _) (dvd_mul_of_dvd_right huv.1 _)

end GaussSecond
