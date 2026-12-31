import GaussSecond.Reduction
import GaussSecond.Lift

/-!
# The small determinants of art. 262

The obstruction for −1 and ±2 is read off from odd values of the principal
forms at determinants −1 and ±2. The modulus need not be prime.
-/

namespace GaussSecond

private theorem of_small_root {p : ℕ} {d : ℤ} (hd : d = -1 ∨ d = 2 ∨ d = -2)
    (h : IsSquare (d : ZMod p)) :
    ∃ x y : ℤ, (p:ℤ) = x^2 - d*y^2 ∨ (p:ℤ) = -(x^2 - d*y^2) := by
  obtain ⟨b,c,hc⟩ := root_int h
  exact small_rep (a := p) (b := b) (c := c) (by omega) hd

private theorem square_mod_eight (z : ℤ) :
    z^2 % 8 = 0 ∨ z^2 % 8 = 1 ∨ z^2 % 8 = 4 := by
  have h : z^2 % 8 = (z % 8)^2 % 8 := by
    rw [sq, sq, ← Int.mul_emod]
  rw [h]
  have hs : z % 8 = 0 ∨ z % 8 = 1 ∨ z % 8 = 2 ∨ z % 8 = 3 ∨ z % 8 = 4 ∨
      z % 8 = 5 ∨ z % 8 = 6 ∨ z % 8 = 7 := by omega
  rcases hs with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- Art. 262 I. A modulus with a square root of −1 is not 3 modulo 4. -/
theorem neg_one_necessary {p : ℕ} (h : IsSquare (-1 : ZMod p)) : p%4 ≠ 3 := by
  obtain ⟨x,y,he⟩ := of_small_root (p := p) (d := -1) (by omega) (by simpa using h)
  have h₁ := square_mod_eight x
  have h₂ := square_mod_eight y
  have h₃ := sq_nonneg x
  have h₄ := sq_nonneg y
  omega

/-- Art. 262 IV. Odd values represented at determinant 2 are ±1 modulo 8. -/
theorem two_necessary {p : ℕ} (hp : p%2=1) (h : IsSquare (2 : ZMod p)) :
    p%8=1 ∨ p%8=7 := by
  obtain ⟨x,y,he⟩ := of_small_root (p := p) (d := 2) (by omega) (by simpa using h)
  have h₁ := square_mod_eight x
  have h₂ := square_mod_eight y
  omega

/-- Art. 262 V. Odd positive values represented at determinant −2
are 1 or 3 modulo 8. -/
theorem neg_two_necessary {p : ℕ} (hp : p%2=1) (h : IsSquare (-2 : ZMod p)) :
    p%8=1 ∨ p%8=3 := by
  obtain ⟨x,y,he⟩ := of_small_root (p := p) (d := -2) (by omega) (by simpa using h)
  have h₁ := square_mod_eight x
  have h₂ := square_mod_eight y
  have h₃ := sq_nonneg x
  have h₄ := sq_nonneg y
  omega

end GaussSecond
