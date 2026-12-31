import S4Lean.Packed
import S4Lean.Evaluation

/-! Non-injectivity on positive integers. There is exactly one use of the
compiled evaluation of the two explicit arrays, in S4Lean.Evaluation. -/
namespace Sigma4

theorem not_injective :
    ¬ Function.Injective (fun n : {n : ℕ // 0 < n} => ∑ d ∈ n.val.divisors, d ^ 4) :=
  Packed.noninj_of_check Certificate.matrix Certificate.primes checked

/-- The same statement in Mathlib's arithmetic-function notation. -/
theorem sigma_four_not_injective :
    ¬ Function.Injective (fun n : ℕ+ => ArithmeticFunction.sigma 4 (n : ℕ)) :=
  not_injective

end Sigma4
