import S4Lean.Concrete
import S4Lean.Evaluation

/-! Non-injectivity on positive integers. The only compiled evaluation
is the check of the explicit arrays in S4Lean.Evaluation. -/
namespace Sigma4

theorem sigma_four_not_injective :
    ¬ Function.Injective (fun n : ℕ+ => ArithmeticFunction.sigma 4 (n : ℕ)) :=
  sigma_four_of_check checked

/-- Expanding Mathlib's divisor sum gives the same statement definitionally. -/
theorem not_injective :
    ¬ Function.Injective (fun n : {n : ℕ // 0 < n} => ∑ d ∈ n.val.divisors, d ^ 4) :=
  sigma_four_not_injective

end Sigma4
