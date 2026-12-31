import Sigma4

#print axioms Sigma4.checked
#print axioms Sigma4.not_injective
#print axioms Sigma4.sigma_four_not_injective

example : ¬ Function.Injective (fun n : {n : ℕ // 0 < n} => ∑ d ∈ n.val.divisors, d ^ 4) :=
  Sigma4.not_injective

example : ¬ Function.Injective (fun n : ℕ+ => ArithmeticFunction.sigma 4 (n : ℕ)) :=
  Sigma4.sigma_four_not_injective
