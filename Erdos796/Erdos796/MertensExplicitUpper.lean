module
public import Erdos796.MeisselMertensProof
public import Erdos796.MertensCutoffCertificate

/-!
# A parameterized upper bound for the Meissel–Mertens constant

Split the defining integral at 100. In the tail estimate, round down only
the terms indexed by primes and apply the elementary Chebyshev bound for θ.
The remaining prime powers contribute a nonnegative extra saving.
-/

@[expose] public section
namespace Erdos796

open Real Finset MeasureTheory
open ArithmeticFunction hiding log

private theorem E₁p_le_of_savings {x a b : ℝ} (hx : 1 ≤ x)
    (hsum : ∑ d ∈ Ioc 0 ⌊x⌋₊, log d ≤ x * log x - a * x)
    (hpow : b * x ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊ with ¬ Nat.Prime d,
      vonMangoldt d * ⌊x / d⌋₊) :
    Mertens.E₁p x ≤ log 4 - (a + b) := by
  have hpos : 0 < x := by linarith
  have hprime :
      x * (log x + Mertens.E₁p x) ≤
        (∑ d ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime d, vonMangoldt d * ⌊x / d⌋₊)
          + Chebyshev.theta x := by
    rw [← Mertens.sum_log_prime_div_eq, Chebyshev.theta, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hpr := (mem_filter.mp hp).2
    rw [vonMangoldt_apply_prime hpr, show x * (log p / p) = log p * (x / p) by ring]
    have hp' := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (x / p)).le
      (log_natCast_nonneg p)
    linarith
  rw [Mertens.sum_log_eq_sum_mangoldt, ← sum_filter_add_sum_filter_not
    (Ioc 0 ⌊x⌋₊) Nat.Prime (fun d => vonMangoldt d * ⌊x / d⌋₊)] at hsum
  apply le_of_mul_le_mul_left _ hpos
  linarith [Chebyshev.theta_le_log4_mul_x hpos.le]

private theorem E₁p_tail_integral_le {c : ℝ}
    (hE : ∀ t : ℝ, 100 ≤ t → Mertens.E₁p t ≤ c) :
    ∫ t : ℝ in Set.Ioi 100, Mertens.E₁p t / (t * log t ^ 2) ≤ c / log 100 := by
  rw [← integ_div_mul_log_sq_clean c (by norm_num : (2 : ℝ) ≤ 100)]
  refine setIntegral_mono_on (integrable_E₁p_div_mul_log_sq_clean (by norm_num))
    (integrable_const_div_mul_log_sq_clean c (by norm_num)) (by measurability) ?_
  intro t ht
  simp only [Set.mem_Ioi] at ht
  exact div_le_div_of_nonneg_right (hE t ht.le)
    (mul_nonneg (by linarith) (sq_nonneg _))

/-- A log-factorial estimate and a lower bound on the contribution of
proper prime powers give additive savings in the finite cutoff bound. -/
theorem mertensM_lt_of_savings (a b : ℝ)
    (hsum : ∀ x : ℝ, 100 ≤ x → ∑ d ∈ Ioc 0 ⌊x⌋₊, log d ≤ x * log x - a * x)
    (hpow : ∀ x : ℝ, 100 ≤ x → b * x ≤
      ∑ d ∈ Ioc 0 ⌊x⌋₊ with ¬ Nat.Prime d, vonMangoldt d * ⌊x / d⌋₊) :
    Mertens.M < (933 : ℝ) / 1000 - (a + b + 2 / 5) / log 100 := by
  have hid := E₂p_eq_clean (x := (100 : ℝ)) (by norm_num)
  unfold Mertens.E₂p at hid
  norm_num only [Nat.floor_ofNat] at hid
  have hprime :
      (∑ p ∈ Ioc (0 : ℕ) 100 with p.Prime, (1 : ℝ) / p) =
        primeHarmonic 100 := by
    rw [← primesLE_eq_filter_Ioc]
    simp [primeHarmonic, one_div]
  rw [hprime] at hid
  have ht := E₁p_tail_integral_le (c := log 4 - (a + b))
    fun x hx => E₁p_le_of_savings (by linarith) (hsum x hx) (hpow x hx)
  have heq : (log 4 - (a + b)) / log 100 =
      (log 4 + 2 / 5) / log 100 - (a + b + 2 / 5) / log 100 := by ring
  rw [heq] at ht
  linarith [finite_cutoff_100_combined_lt]

/-- The original cutoff estimate follows immediately without any savings. -/
theorem mertensM_lt_933_div_1000 : Mertens.M < (933 : ℝ) / 1000 := by
  have h := mertensM_lt_of_savings 0 0
    (fun x hx => by simpa using Mertens.sum_log_le (x := x) (by linarith))
    (fun x _ => by
      rw [zero_mul]
      exact sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))
  exact h.trans_le (sub_le_self _ (div_nonneg (by norm_num) (log_nonneg (by norm_num))))

end Erdos796
