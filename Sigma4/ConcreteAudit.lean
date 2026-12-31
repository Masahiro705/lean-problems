import S4Lean.Concrete

#print axioms Sigma4.sigma_four_of_check

example (h : Sigma4.Packed.checkText Sigma4.Certificate.matrix Sigma4.Certificate.primes = true) :
    ¬ Function.Injective (fun n : ℕ+ => ArithmeticFunction.sigma 4 (n : ℕ)) :=
  Sigma4.sigma_four_of_check h
