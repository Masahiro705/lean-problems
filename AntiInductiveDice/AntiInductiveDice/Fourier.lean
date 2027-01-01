import AntiInductiveDice.Core
import AntiInductiveDice.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace AntiInductiveDice
open scoped BigOperators
open MeasureTheory intervalIntegral
noncomputable section

def phase (k : ℤ) (t : ℝ) : ℂ := Complex.exp (↑((k : ℝ)*t)*Complex.I)

theorem phase_add (k l : ℤ) (t : ℝ) : phase (k+l) t = phase k t * phase l t := by
  unfold phase
  rw [Int.cast_add, add_mul, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phase_re (k : ℤ) (t : ℝ) : (phase k t).re = Real.cos ((k : ℝ)*t) := by
  simp [phase, Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im]

theorem phase_im (k : ℤ) (t : ℝ) : (phase k t).im = Real.sin ((k : ℝ)*t) := by
  simp [phase, Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im]

def delta {n : ℕ} (g : Game n) : ℤ := (total g : ℤ) - 6*(n : ℤ)
def roundDelta (r : Round) : ℤ := (step r : ℤ)-6

theorem delta_cons {n : ℕ} (r : Round) (g : Game n) :
    delta (Fin.cons r g) = roundDelta r + delta g := by
  simp [delta, total_cons, roundDelta, Nat.cast_succ, Nat.cast_add]
  ring

theorem phase_sum (n : ℕ) (t : ℝ) :
    (∑ g : Game n, phase (delta g) t) = (∑ r : Round, phase (roundDelta r) t)^n := by
  induction n with
  | zero =>
    have h : ∀ g : Game 0, delta g = 0 := by intro g; simp [delta,total]
    simp [h, phase]
  | succ n ih =>
    rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Round)).symm _
      (fun rg : Round × Game n => phase (roundDelta rg.1 + delta rg.2) t)]
    · rw [Fintype.sum_prod_type, pow_succ', ← ih]
      simp only [phase_add, ← Finset.mul_sum, ← Finset.sum_mul]
    · intro g
      rw [← delta_cons]
      have h : Fin.cons ((Fin.consEquiv (fun _ : Fin (n+1) => Round)).symm g).1
          ((Fin.consEquiv (fun _ : Fin (n+1) => Round)).symm g).2 = g :=
        (Fin.consEquiv (fun _ : Fin (n+1) => Round)).apply_symm_apply g
      rw [h]

theorem phase_round_sum (t : ℝ) :
    (∑ r : Round, phase (roundDelta r) t) =
      ∑ j ∈ Finset.range 13, (bin j : ℂ) * phase ((j : ℤ)-6) t := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range 13)
    (g := step) (fun r _ => Finset.mem_range.2 (by have := step_le r; omega))]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∑ _r ∈ Finset.univ.filter (fun r : Round => step r = j),
        phase ((j : ℤ)-6) t := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [roundDelta, (Finset.mem_filter.mp hr).2]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← bin_eq]

private theorem cos2 (t : ℝ) : Real.cos (2*t) = 2*(Real.cos t)^2 - 1 := by
  rw [show (2:ℝ)*t = (1:ℝ)*t+t by ring, Real.cos_add]
  simp only [one_mul]
  linear_combination (-1) * Real.sin_sq_add_cos_sq t

private theorem sin2 (t : ℝ) : Real.sin (2*t) = 2*(Real.cos t)*(Real.sin t) := by
  rw [show (2:ℝ)*t = (1:ℝ)*t+t by ring, Real.sin_add]
  simp only [one_mul]
  ring

private theorem cos3 (t : ℝ) : Real.cos (3*t) = 4*(Real.cos t)^3 - 3*(Real.cos t) := by
  rw [show (3:ℝ)*t = (2:ℝ)*t+t by ring, Real.cos_add]
  rw [cos2, sin2]
  linear_combination (-2*(Real.cos t)) * Real.sin_sq_add_cos_sq t

private theorem sin3 (t : ℝ) : Real.sin (3*t) = 4*(Real.cos t)^2*(Real.sin t) - (Real.sin t) := by
  rw [show (3:ℝ)*t = (2:ℝ)*t+t by ring, Real.sin_add]
  rw [sin2, cos2]
  ring

private theorem cos4 (t : ℝ) : Real.cos (4*t) = 8*(Real.cos t)^4 - 8*(Real.cos t)^2 + 1 := by
  rw [show (4:ℝ)*t = (3:ℝ)*t+t by ring, Real.cos_add]
  rw [cos3, sin3]
  linear_combination (1 - 4*(Real.cos t)^2) * Real.sin_sq_add_cos_sq t

private theorem sin4 (t : ℝ) : Real.sin (4*t) = 8*(Real.cos t)^3*(Real.sin t) - 4*(Real.cos t)*(Real.sin t) := by
  rw [show (4:ℝ)*t = (3:ℝ)*t+t by ring, Real.sin_add]
  rw [sin3, cos3]
  ring

private theorem cos5 (t : ℝ) : Real.cos (5*t) = 16*(Real.cos t)^5 - 20*(Real.cos t)^3 + 5*(Real.cos t) := by
  rw [show (5:ℝ)*t = (4:ℝ)*t+t by ring, Real.cos_add]
  rw [cos4, sin4]
  linear_combination (-8*(Real.cos t)^3 + 4*(Real.cos t)) * Real.sin_sq_add_cos_sq t

private theorem sin5 (t : ℝ) : Real.sin (5*t) = 16*(Real.cos t)^4*(Real.sin t) - 12*(Real.cos t)^2*(Real.sin t) + (Real.sin t) := by
  rw [show (5:ℝ)*t = (4:ℝ)*t+t by ring, Real.sin_add]
  rw [sin4, cos4]
  ring

private theorem cos6 (t : ℝ) : Real.cos (6*t) = 32*(Real.cos t)^6 - 48*(Real.cos t)^4 + 18*(Real.cos t)^2 - 1 := by
  rw [show (6:ℝ)*t = (5:ℝ)*t+t by ring, Real.cos_add]
  rw [cos5, sin5]
  linear_combination (-16*(Real.cos t)^4 + 12*(Real.cos t)^2 - 1) * Real.sin_sq_add_cos_sq t

private theorem sin6 (t : ℝ) : Real.sin (6*t) = 32*(Real.cos t)^5*(Real.sin t) - 32*(Real.cos t)^3*(Real.sin t) + 6*(Real.cos t)*(Real.sin t) := by
  rw [show (6:ℝ)*t = (5:ℝ)*t+t by ring, Real.sin_add]
  rw [sin5, cos5]
  ring

theorem characteristic (t : ℝ) :
    (∑ r : Round, phase (roundDelta r) t) = 36 * phi t := by
  rw [phase_round_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [bin]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re,
      Complex.zero_re, Complex.zero_im, phase_re, phase_im, phi]
    norm_num [Real.cos_neg, Real.sin_neg, neg_mul, cos2, cos3, cos4, cos5, cos6, R]
    ring
  · simp only [Complex.add_im, Complex.mul_im,
      Complex.zero_re, Complex.zero_im, phase_re, phase_im, phi]
    norm_num [Real.cos_neg, Real.sin_neg, neg_mul, sin2, sin3, sin4, sin5, sin6, B]
    ring

def kernelPos (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, (Real.cos ((j : ℝ)*t) + Real.cos (((j+1 : ℕ) : ℝ)*t))

def kernel (k : ℤ) (t : ℝ) : ℝ :=
  if 0 ≤ k then kernelPos k.natAbs t else -kernelPos k.natAbs t

theorem continuous_kernelPos (k : ℕ) : Continuous (kernelPos k) := by
  unfold kernelPos
  fun_prop

theorem continuous_kernel (k : ℤ) : Continuous (kernel k) := by
  unfold kernel
  split
  · exact continuous_kernelPos _
  · exact (continuous_kernelPos _).neg

theorem kernelPos_mul_sin (k : ℕ) (t : ℝ) :
    kernelPos k t * Real.sin t = (1+Real.cos t)*Real.sin ((k : ℝ)*t) := by
  induction k with
  | zero => simp [kernelPos]
  | succ k ih =>
    unfold kernelPos at *
    rw [Finset.sum_range_succ, add_mul, ih]
    push_cast
    rw [add_mul ((k : ℝ)) 1 t, one_mul, Real.sin_add, Real.cos_add]
    linear_combination -(Real.sin ((k:ℝ)*t)) * Real.sin_sq_add_cos_sq t

theorem kernel_mul_sin (k : ℤ) (t : ℝ) :
    kernel k t * Real.sin t = (1+Real.cos t)*Real.sin ((k : ℝ)*t) := by
  unfold kernel
  split_ifs with h
  · rw [kernelPos_mul_sin]
    have hk := Int.natAbs_of_nonneg h
    exact congrArg (fun x : ℤ => (1+Real.cos t)*Real.sin ((x : ℝ)*t)) hk
  · rw [neg_mul, kernelPos_mul_sin]
    have hk : (k.natAbs : ℤ) = -k := by omega
    have hk' : (k.natAbs : ℝ) = -(k : ℝ) := by
      rw [← Int.cast_natCast, hk, Int.cast_neg]
    rw [hk', neg_mul, Real.sin_neg]
    ring

theorem cos_integral (k : ℕ) :
    (∫ t in (0:ℝ)..Real.pi, Real.cos ((k : ℝ)*t)) = if k = 0 then Real.pi else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · have hkn : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    rw [if_neg hk, intervalIntegral.integral_comp_mul_left _ hkn]
    simp [intervalIntegral.integral_const, integral_cos, Real.sin_nat_mul_pi]

theorem kernelPos_integral (k : ℕ) :
    (∫ t in (0:ℝ)..Real.pi, kernelPos k t) = if k = 0 then 0 else Real.pi := by
  induction k with
  | zero => simp [kernelPos]
  | succ k ih =>
    unfold kernelPos
    simp_rw [Finset.sum_range_succ]
    rw [intervalIntegral.integral_add]
    · change (∫ t in (0:ℝ)..Real.pi, kernelPos k t) + _ = _
      rw [ih, intervalIntegral.integral_add, cos_integral, cos_integral]
      · by_cases hk : k = 0 <;> simp [hk]
      · exact (by fun_prop : Continuous fun t : ℝ => Real.cos ((k:ℝ)*t)).intervalIntegrable _ _
      · exact (by fun_prop : Continuous fun t : ℝ => Real.cos (((k+1:ℕ):ℝ)*t)).intervalIntegrable _ _
    · exact (continuous_kernelPos k).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun t : ℝ => Real.cos ((k:ℝ)*t) + Real.cos (((k+1:ℕ):ℝ)*t)).intervalIntegrable _ _

theorem kernel_integral (k : ℤ) :
    (∫ t in (0:ℝ)..Real.pi, kernel k t) = Real.pi * (if k > 0 then 1 else if k < 0 then -1 else 0) := by
  unfold kernel
  by_cases h : 0 ≤ k
  · simp_rw [if_pos h]
    rw [kernelPos_integral]
    by_cases hk : k = 0
    · simp [hk]
    · have hp : 0 < k := by omega
      have hn : k.natAbs ≠ 0 := by omega
      simp [hp, hn]
  · simp_rw [if_neg h]
    rw [intervalIntegral.integral_neg, kernelPos_integral]
    have hn : k.natAbs ≠ 0 := by omega
    have hk : k < 0 := by omega
    have hk' : ¬0 < k := by omega
    simp [hn, hk, hk']

def H (n : ℕ) (t : ℝ) : ℝ := (∑ g : Game n, kernel (delta g) t) / (36:ℝ)^n

theorem H_cont (n : ℕ) : Continuous (H n) := by
  unfold H
  apply Continuous.div_const
  exact continuous_finsetSum _ fun i _ => continuous_kernel _

theorem H_mul_sin (n : ℕ) (t : ℝ) :
    H n t * Real.sin t = (1+Real.cos t) * (phi t ^ n).im := by
  have h := phase_sum n t
  rw [characteristic, mul_pow] at h
  have him := congrArg Complex.im h
  rw [Complex.im_sum] at him
  simp only [phase_im, Complex.mul_im] at him
  have hn : ((36:ℂ)^n).re = (36:ℝ)^n := by norm_cast
  have hn' : ((36:ℂ)^n).im = 0 := by norm_cast
  rw [hn, hn', zero_mul, add_zero] at him
  unfold H
  rw [div_mul_eq_mul_div, Finset.sum_mul]
  simp_rw [kernel_mul_sin]
  rw [← Finset.mul_sum, him]
  have h36 : (36:ℝ)^n ≠ 0 := by positivity
  field_simp

theorem H_integral (n : ℕ) :
    (∫ t in (0:ℝ)..Real.pi, H n t) = Real.pi * (difference n : ℝ) / (36:ℝ)^n := by
  unfold H
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum]
  · simp_rw [kernel_integral, ← Finset.mul_sum]
    congr 2
    unfold difference
    push_cast
    apply Finset.sum_congr rfl
    intro g _
    unfold delta score
    split_ifs <;> norm_cast <;> omega
  · intro g _
    exact (continuous_kernel _).intervalIntegrable _ _

end
end AntiInductiveDice
