import GaussSecond.Reduction
import GaussSecond.Composition
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.Prime.Lemmas

/-!
# Returning to the principal form along powers of a split prime

We use only the sequence of forms whose leading coefficients are powers of
a fixed prime. Proper equivalence of two members cancels the smaller power.
Having all roots in a common nonzero branch modulo the odd prime permits
this cancellation over the integers and leaves a primitive representation.
-/

namespace GaussSecond

/-- The first column of a proper change of variables, evaluated against
the two systems of coefficients. -/
private theorem first_column {a b c a' b' r s t u : ℤ}
    (h : r*u - s*t = 1)
    (ha : a*r^2 + 2*b*r*t + c*t^2 = a')
    (hb : a*r*s + b*(r*u+s*t) + c*t*u = b') :
    (b + b')*t = a'*u - a*r := by
  rw [← ha, ← hb]
  calc
    _ = (a*r^2 + 2*b*r*t + c*t^2)*u - a*r +
        (a*r+b*t)*(1-(r*u-s*t)) := by ring
    _ = _ := by rw [h]; ring

/-- Every such sequence yields a positive power primitively represented
by the principal form. No assertion of unique factorization is used. -/
theorem norm_power {q : ℕ} (hq : q.Prime) {D : ℤ} (hD : ∀ z : ℤ, z ^ 2 ≠ D)
    (b c : ℕ → ℤ) (det : ∀ n, b n ^ 2 - (q:ℤ)^n * c n = D)
    (cop : ∀ i j, ¬ (q:ℤ) ∣ b i + b j) :
    ∃ n : ℕ, 0 < n ∧ ∃ x y : ℤ, x^2 - D*y^2 = (q:ℤ)^n ∧ ¬ (q:ℤ) ∣ y := by
  have hp := Nat.prime_iff_prime_int.mp hq
  obtain ⟨i,j,hij,r,s,t,u,h,ha,hb,_⟩ :=
    reduction_pigeonhole D hD (fun n => (q:ℤ)^n) b c det
  have ht : (q:ℤ)^i ∣ t := by
    apply hp.pow_dvd_of_dvd_mul_left i (cop i j)
    rw [first_column h ha hb]
    exact Int.dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow _ hij.le) _) (dvd_mul_right _ _)
  obtain ⟨y, rfl⟩ := ht
  have hj : 0 < j-i := by omega
  -- The factor of level zero is principal. In the product Fᵢ · F₀ = Fᵢ,
  -- undo its shear so that the result is precisely the column (r, qⁱ y).
  obtain ⟨_,t,_,_,mul⟩ := tower_compose hq b c det cop i 0
  have prod := mul 1 0 (r-t*y) y
  simp only [pow_zero, zero_mul, mul_zero, mul_one, one_mul, add_zero,
    sub_zero, sub_add_cancel] at prod
  have h0 : evalForm 1 (b 0) (c 0) (r-t*y) y = (r-t*y + b 0*y)^2 - D*y^2 := by
    rw [← det 0, pow_zero]
    simpa only [one_mul] using principal_action 1 (b 0) (c 0) (r-t*y) y
  have hnorm : (r-t*y + b 0*y)^2 - D*y^2 = (q:ℤ)^(j-i) := by
    apply mul_left_cancel₀ (pow_ne_zero i hp.ne_zero)
    rw [← pow_add, Nat.add_sub_of_le hij.le, ← h0]
    have hlead : evalForm ((q:ℤ)^i) (b i) (c i) 1 0 = (q:ℤ)^i := by simp [evalForm]
    rw [hlead] at prod
    exact prod.trans ha
  refine ⟨j-i, hj, r-t*y + b 0*y, y, hnorm, ?_⟩
  intro hy
  have hx : (q:ℤ) ∣ (r-t*y + b 0*y)^2 := by
    rw [sub_eq_iff_eq_add.mp hnorm]
    exact Int.dvd_add (dvd_pow_self _ hj.ne')
      (dvd_mul_of_dvd_right (hy.trans (dvd_pow_self y (by decide : 2 ≠ 0))) _)
  have hr : (q:ℤ) ∣ r := by
    have h' := Int.dvd_sub (hp.dvd_of_dvd_pow hx) (dvd_mul_of_dvd_right hy (b 0))
    rw [add_sub_cancel_right] at h'
    simpa using dvd_add h' (dvd_mul_of_dvd_right hy t)
  apply hp.not_dvd_one
  rw [← h]
  exact Int.dvd_sub (dvd_mul_of_dvd_left hr _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hy _) _)

end GaussSecond
