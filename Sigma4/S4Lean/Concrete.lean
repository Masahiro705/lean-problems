import S4Lean.Packed
import Certificate.Data

/-! The implication for the exact embedded data is checked independently
of the native evaluation, including all its definitions and proof dependencies. -/
namespace Sigma4

theorem sigma_four_of_check
    (h : Packed.checkText Certificate.matrix Certificate.primes = true) :
    ¬ Function.Injective (fun n : ℕ+ => ArithmeticFunction.sigma 4 (n : ℕ)) :=
  Packed.noninj_of_check _ _ h

end Sigma4
