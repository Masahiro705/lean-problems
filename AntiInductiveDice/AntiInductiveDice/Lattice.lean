import AntiInductiveDice.Tail

namespace AntiInductiveDice
open MeasureTheory
noncomputable section

/-- If 0 ≤ u < 1, the sign changes from that of k only at k = 0, u > 0. -/
def shiftedKernel (u : ℝ) (k : ℤ) (t : ℝ) :=
  kernel k t + (if u = 0 then 0 else Real.cos ((k:ℝ)*t))

theorem shifted_integral {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) (k : ℤ) :
    (∫ t in (0:ℝ)..Real.pi, shiftedKernel u k t) =
      Real.pi * (if 0 < (k:ℝ)+u then 1 else if (k:ℝ)+u < 0 then -1 else 0) := by
  by_cases h : u = 0
  · subst u
    simpa [shiftedKernel] using kernel_integral k
  simp only [shiftedKernel, ite_eq_right h]
  rw [intervalIntegral.integral_add ((continuous_kernel k).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ => Real.cos ((k:ℝ)*t)).intervalIntegrable _ _),
    kernel_integral]
  rcases lt_trichotomy k 0 with hk|hk|hk
  · have h1 : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have h2 : (k:ℝ)+u < 0 := by linarith
    have h3 : (k.natAbs : ℤ) = -k := by omega
    have h4 := cos_integral k.natAbs
    have h5 : (k.natAbs:ℝ) = -(k:ℝ) := by simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun z : ℤ => (z:ℝ)) h3
    simp only [h5, neg_mul, Real.cos_neg, ite_eq_right (show k.natAbs ≠ 0 by omega)] at h4
    simp [hk, not_lt.mpr hk.le, h2, not_lt.mpr h2.le, h4]
  · subst k
    have hu0 : 0 < u := lt_of_le_of_ne hu (Ne.symm h)
    simp [hu0]
  · have h2 : 0 < (k:ℝ)+u := by positivity
    have h3 : (k.natAbs : ℤ) = k := by omega
    have h4 := cos_integral k.natAbs
    have h5 : (k.natAbs:ℝ) = (k:ℝ) := by simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun z : ℤ => (z:ℝ)) h3
    simp only [h5, ite_eq_right (show k.natAbs ≠ 0 by omega)] at h4
    simp [hk,h2,h4]

def realWeight (u t : ℝ) :=
  (if u = 0 then 0 else (1:ℝ))*Real.cos (u*t) - weight t*Real.sin (u*t)

def imagWeight (u t : ℝ) :=
  (if u = 0 then 0 else (1:ℝ))*Real.sin (u*t) + weight t*Real.cos (u*t)

/-- Fourier representation after translating the lattice by u. -/
theorem shifted_identity (u : ℝ) (k : ℤ) {t : ℝ} (ht : 0 < t) (hp : t < Real.pi) :
    shiftedKernel u k t = realWeight u t * Real.cos (((k:ℝ)+u)*t) +
      imagWeight u t * Real.sin (((k:ℝ)+u)*t) := by
  have hs := (Real.sin_pos_of_pos_of_lt_pi ht hp).ne'
  have he : kernel k t = weight t * Real.sin ((k:ℝ)*t) := by
    rw [weight, div_mul_eq_mul_div]
    exact (eq_div_iff hs).mpr (kernel_mul_sin k t)
  unfold shiftedKernel realWeight imagWeight
  rw [he, add_mul (k:ℝ) u t, Real.cos_add, Real.sin_add]
  split_ifs
  · linear_combination -(weight t*Real.sin ((k:ℝ)*t)) * (Real.sin_sq_add_cos_sq (u*t))
  · linear_combination -(weight t*Real.sin ((k:ℝ)*t) + Real.cos ((k:ℝ)*t)) *
      (Real.sin_sq_add_cos_sq (u*t))

end
end AntiInductiveDice
