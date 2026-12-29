module

-- Ported from Gajjala (see NOTICE). Use Mathlib's prime number theorem directly.
public import Erdos796.BaselineAsymptotic
import Mathlib.NumberTheory.LSeries.WeakPNT

@[expose] public section

/-! Specialize the real-variable prime number theorem to natural arguments. -/

namespace Erdos796

open Filter Topology Asymptotics

/-- The prime number theorem in the exact normalization used by both reductions. -/
theorem primeNumberTheorem : PrimeNumberTheorem := by
  have hEqNat :
      (fun n : ℕ => (Nat.primeCounting n : ℝ)) ~[atTop]
        (fun n : ℕ => (n : ℝ) / Real.log (n : ℝ)) := by
    simpa only [Function.comp_def, Nat.floor_natCast] using
      Nat.isEquivalent_primeCounting.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
  have hdenom : ∀ᶠ n : ℕ in atTop, (n : ℝ) / Real.log (n : ℝ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    exact div_ne_zero (by positivity) (Real.log_pos (by exact_mod_cast hn)).ne'
  exact (isEquivalent_iff_tendsto_one hdenom).mp hEqNat

end Erdos796
