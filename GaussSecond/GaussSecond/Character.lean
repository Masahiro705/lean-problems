import GaussSecond.Lift

/-!
# Forms and characters (Disquisitiones arithmeticae, arts. 154, 229)

A single determinant identity gives the congruence associated to a primitive
representation and the character attached to a ramified prime. Gauss writes
(a,b,c) for a form whose middle coefficient is 2 b.
-/

namespace GaussSecond

def evalForm (a b c x y : ℤ) : ℤ := a*x^2 + 2*b*x*y + c*y^2

/-- The determinant of the Gram matrix in the two given vectors. -/
theorem eval_product (a b c x y z w : ℤ) :
    evalForm a b c x y * evalForm a b c z w =
      (a*x*z + b*(x*w+y*z) + c*y*w)^2 - (b^2-a*c)*(x*w-y*z)^2 := by
  unfold evalForm
  ring

/-- A primitive representation produces a square root of the determinant
modulo the represented number. -/
theorem represented_root {a b c x y : ℤ} (h : IsCoprime x y) :
    ∃ B : ℤ, evalForm a b c x y ∣ B^2 - (b^2-a*c) := by
  obtain ⟨w,t,hw⟩ := h
  have det : x*w-y*(-t) = 1 := by linarith
  have e := eval_product a b c x y (-t) w
  rw [det, one_pow, mul_one] at e
  exact ⟨_,evalForm a b c (-t) w,e.symm⟩

/-- The character is independent of the chosen value prime to p. -/
theorem same_character {p : ℕ} [Fact p.Prime] {a b c : ℤ} (hd : (p:ℤ) ∣ b^2-a*c)
    {x y z w : ℤ} (h : ¬(p:ℤ) ∣ evalForm a b c x y) (k : ¬(p:ℤ) ∣ evalForm a b c z w) :
    legendreSym p (evalForm a b c x y) = legendreSym p (evalForm a b c z w) := by
  let m := evalForm a b c x y
  let n := evalForm a b c z w
  have hm : (m : ZMod p) ≠ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr h
  have hn : (n : ZMod p) ≠ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr k
  have hd' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  have hprod : legendreSym p (m*n) = 1 := by
    apply (legendreSym.eq_one_iff p (by rw [Int.cast_mul]; exact mul_ne_zero hm hn)).mpr
    rw [show m*n = _ from eval_product a b c x y z w, Int.cast_sub, Int.cast_mul, hd',
      zero_mul, sub_zero, Int.cast_pow]
    exact ⟨_,pow_two _⟩
  rw [legendreSym.mul] at hprod
  change legendreSym p m = legendreSym p n
  calc
    _ = legendreSym p m * legendreSym p n ^ 2 := by rw [legendreSym.sq_one p hn, mul_one]
    _ = _ := by rw [sq, ← mul_assoc, hprod, one_mul]

end GaussSecond
