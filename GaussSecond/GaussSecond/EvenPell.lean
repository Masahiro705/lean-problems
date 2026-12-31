import GaussSecond.Pell

/-!
# The case p ≡ 3 mod 8 by the form (p, 0, −2)

For determinant 2p, the two possible diagonal forms are distinguished by the
congruence modulo eight. This argument uses neither supplement for 2 nor
reciprocity.
-/

namespace GaussSecond

private lemma squares_mod_eight (y : ℤ) :
    y^2 % 8 = 0 ∨ y^2 % 8 = 1 ∨ y^2 % 8 = 4 := by
  rw [sq, Int.mul_emod]
  have hr : y%8 = 0 ∨ y%8 = 1 ∨ y%8 = 2 ∨ y%8 = 3 ∨
      y%8 = 4 ∨ y%8 = 5 ∨ y%8 = 6 ∨ y%8 = 7 := by omega
  rcases hr with h|h|h|h|h|h|h|h <;> rw [h] <;> decide

/-- For p ≡ 3 mod 8 it is (p, 0, −2) that represents unity. -/
theorem even_diagonal_pell {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3)
    (hneg : ¬ IsSquare (-1 : ZMod p)) :
    ∃ x y : ℤ, (p:ℤ)*x^2 - 2*y^2 = 1 := by
  have h := diagonal_pell_of_mod hp Nat.prime_two (by omega) (.inr (by omega)) hneg
  norm_num at h
  refine h.resolve_right ?_
  rintro ⟨x,y,hxy⟩
  have hm := Int.mul_emod (p:ℤ) (y^2) 8
  rw [show (p:ℤ) % 8 = 3 by omega] at hm
  have hx := Int.sq_emod_four x
  rcases squares_mod_eight y with h|h|h <;> omega

/-- Diagonal-form version of the argument for the character of −2 at p ≡ 3 mod 8. -/
theorem minus_two_of_three {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3)
    (hneg : ¬ IsSquare (-1 : ZMod p)) : IsSquare (-2 : ZMod p) := by
  obtain ⟨x,y,hxy⟩ := even_diagonal_pell hp hp8 hneg
  have e := congrArg (fun t : ℤ => (t : ZMod p)) hxy
  push_cast at e
  rw [ZMod.natCast_self, zero_mul, zero_sub] at e
  refine ⟨(-2 : ZMod p)*y, ?_⟩
  linear_combination (2 : ZMod p) * e

end GaussSecond
