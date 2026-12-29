module

public import Gamma796.Limit

@[expose] public section

/-!
# A rational modulus for the canonical finite optima

At a sixth-power cutoff all fractional powers in the analytic error reduce
to rational powers of integers. These estimates give an effective precision
guarantee; the required finite search may still be enormous.
-/

namespace Erdos796

/-- Rational upper bound for the error at cutoff n⁶+1, for positive n. -/
def sixthPowerWidth (n : ℕ) : ℚ :=
  6 / (n : ℚ) + (9 / 2) / (n : ℚ)^2 + 1 / (n : ℚ)^3

theorem finiteOptimum_sixthPower {n : ℕ} (hn : 0 < n) :
    0 < Gamma - finiteOptimum (n^6 + 1) ∧
    Gamma - finiteOptimum (n^6 + 1) ≤ (sixthPowerWidth n : ℝ) := by
  refine ⟨sub_pos.mpr (finiteOptimum_lt_Gamma _),
    (finiteOptimum_error (J := n^6) (by positivity)).trans_eq ?_⟩
  have h : (0 : ℝ) ≤ n := by positivity
  rw [gammaTailBound, Nat.cast_pow, ← Real.rpow_natCast_mul h,
    ← Real.rpow_natCast_mul h, ← Real.rpow_natCast_mul h]
  rw [show (↑(6 : ℕ) : ℝ) * -(1/2 : ℝ) = -↑(3 : ℕ) by norm_num,
    show (↑(6 : ℕ) : ℝ) * -(1/6 : ℝ) = -↑(1 : ℕ) by norm_num,
    show (↑(6 : ℕ) : ℝ) * -(1/3 : ℝ) = -↑(2 : ℕ) by norm_num,
    Real.rpow_neg h, Real.rpow_neg h, Real.rpow_neg h,
    Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
  unfold sixthPowerWidth
  push_cast
  ring

theorem sixthPowerWidth_lt {t : ℕ} (ht : 0 < t) :
    sixthPowerWidth (12*t) < 1 / (t : ℚ) := by
  have ht' : (1 : ℚ) ≤ t := by exact_mod_cast ht
  unfold sixthPowerWidth
  push_cast
  field_simp
  nlinarith [sq_nonneg ((t : ℚ) - 1)]

/-- A uniform modulus using only integer operations in the cutoff. -/
theorem finiteOptimum_precision {t : ℕ} (ht : 0 < t) :
    0 < Gamma - finiteOptimum ((12*t)^6 + 1) ∧
    Gamma - finiteOptimum ((12*t)^6 + 1) < 1 / (t : ℝ) := by
  have h := finiteOptimum_sixthPower (n := 12*t) (by positivity)
  refine ⟨h.1, h.2.trans_lt ?_⟩
  have hw := (Rat.cast_lt (K := ℝ)).mpr (sixthPowerWidth_lt ht)
  push_cast at hw
  exact hw

end Erdos796
