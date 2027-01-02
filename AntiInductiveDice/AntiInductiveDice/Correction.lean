import AntiInductiveDice.Limit

namespace AntiInductiveDice
open MeasureTheory
open scoped Nat
noncomputable section

/-- The polynomial multiplying the Gaussian at order 1/n in the scaled integral.
Here a and b are phase coefficients and d is the quartic log-modulus coefficient. -/
def correctionPolynomial (a b d x : ℝ) :=
  (2*b-a/6)*x^4 + 2*a*d*x^6 - a^3/3*x^8

theorem integral4 (c : ℝ) (hc : 0 < c) :
    (∫ x in Set.Ioi (0:ℝ), x^4*Real.exp (-c*x^2)) =
      3*Real.sqrt Real.pi / (8*c^2*Real.sqrt c) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := (2:ℝ)) (q := (4:ℝ))
    (b := c) (by norm_num) (by norm_num) hc
  have hg : Real.Gamma (5/2) = 3*Real.sqrt Real.pi/4 := by
    have h' := Real.Gamma_nat_add_half 2
    norm_num [Nat.doubleFactorial] at h'
    convert h' using 1
  norm_num [Real.rpow_natCast] at h
  have hr : c^(-(5/2):ℝ) = (c^2*Real.sqrt c)⁻¹ := by
    rw [Real.rpow_neg hc.le, show (5/2:ℝ) = 2 + 1/2 by norm_num, Real.rpow_add hc,
      ← Real.sqrt_eq_rpow, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  rw [hg, hr] at h
  simp only [neg_mul]
  rw [h]
  ring

theorem integral6 (c : ℝ) (hc : 0 < c) :
    (∫ x in Set.Ioi (0:ℝ), x^6*Real.exp (-c*x^2)) =
      15*Real.sqrt Real.pi / (16*c^3*Real.sqrt c) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := (2:ℝ)) (q := (6:ℝ))
    (b := c) (by norm_num) (by norm_num) hc
  have hg : Real.Gamma (7/2) = 15*Real.sqrt Real.pi/8 := by
    have h' := Real.Gamma_nat_add_half 3
    norm_num [Nat.doubleFactorial] at h'
    convert h' using 1
  norm_num [Real.rpow_natCast] at h
  have hr : c^(-(7/2):ℝ) = (c^3*Real.sqrt c)⁻¹ := by
    rw [Real.rpow_neg hc.le, show (7/2:ℝ) = 3 + 1/2 by norm_num, Real.rpow_add hc,
      ← Real.sqrt_eq_rpow, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  rw [hg, hr] at h
  simp only [neg_mul]
  rw [h]
  ring

theorem integral8 (c : ℝ) (hc : 0 < c) :
    (∫ x in Set.Ioi (0:ℝ), x^8*Real.exp (-c*x^2)) =
      105*Real.sqrt Real.pi / (32*c^4*Real.sqrt c) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := (2:ℝ)) (q := (8:ℝ))
    (b := c) (by norm_num) (by norm_num) hc
  have hg : Real.Gamma (9/2) = 105*Real.sqrt Real.pi/16 := by
    have h' := Real.Gamma_nat_add_half 4
    norm_num [Nat.doubleFactorial] at h'
    convert h' using 1
  norm_num [Real.rpow_natCast] at h
  have hr : c^(-(9/2):ℝ) = (c^4*Real.sqrt c)⁻¹ := by
    rw [Real.rpow_neg hc.le, show (9/2:ℝ) = 4 + 1/2 by norm_num, Real.rpow_add hc,
      ← Real.sqrt_eq_rpow, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  rw [hg, hr] at h
  simp only [neg_mul]
  rw [h]
  ring

/-- Integral of the candidate correction, valid also for a vanishing cubic term. -/
theorem correction_integral (a b d v : ℝ) (hv : 0 < v) :
    (∫ x in Set.Ioi (0:ℝ), correctionPolynomial a b d x * Real.exp (-(v/2)*x^2)) =
    ((2*b-a/6)*3/v + 2*a*d*15/v^2 - a^3/3*105/v^3) *
      (∫ x in Set.Ioi (0:ℝ), x^2*Real.exp (-(v/2)*x^2)) := by
  have hc : 0 < v/2 := by positivity
  have hi (k : ℕ) (m : ℝ) : IntegrableOn
      (fun x : ℝ => m*(x^k*Real.exp (-(v/2)*x^2))) (Set.Ioi 0) := by
    have h : IntegrableOn (fun x : ℝ => x^k*Real.exp (-(v/2)*x^2)) (Set.Ioi 0) := by
      simpa only [Real.rpow_natCast] using integrableOn_rpow_mul_exp_neg_mul_sq
        hc (s := (k:ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact h.const_mul m
  have hp (x : ℝ) : correctionPolynomial a b d x * Real.exp (-(v/2)*x^2) =
      (2*b-a/6)*(x^4*Real.exp (-(v/2)*x^2)) + 2*a*d*(x^6*Real.exp (-(v/2)*x^2)) -
      a^3/3*(x^8*Real.exp (-(v/2)*x^2)) := by unfold correctionPolynomial; ring
  simp_rw [hp]
  have hs : IntegrableOn (fun x : ℝ => (2*b-a/6)*(x^4*Real.exp (-(v/2)*x^2)) +
      2*a*d*(x^6*Real.exp (-(v/2)*x^2))) (Set.Ioi 0) :=
    (hi 4 (2*b-a/6)).add (hi 6 (2*a*d))
  rw [integral_sub hs (hi 8 (a^3/3)),
    integral_add (hi 4 (2*b-a/6)) (hi 6 (2*a*d)), integral_const_mul, integral_const_mul,
    integral_const_mul, integral4 _ hc, integral6 _ hc, integral8 _ hc, gauss2 _ hc]
  field_simp
  ring

theorem dice_correction_integral :
    (∫ x in Set.Ioi (0:ℝ), correctionPolynomial (1/12) (31/72) (-385/96) x *
      Real.exp (-(61/12)*x^2)) =
    (1666737/1815848) * (∫ x in Set.Ioi (0:ℝ), x^2/6*Real.exp (-(61/12)*x^2)) := by
  have h := correction_integral (1/12) (31/72) (-385/96) (61/6) (by norm_num)
  rw [show (61/6:ℝ)/2 = 61/12 by norm_num] at h
  rw [h, show (∫ x in Set.Ioi (0:ℝ), x^2/6*Real.exp (-(61/12)*x^2)) =
    (∫ x in Set.Ioi (0:ℝ), x^2*Real.exp (-(61/12)*x^2)) / 6 by
      rw [← integral_div]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by ring]
  ring

end
end AntiInductiveDice
