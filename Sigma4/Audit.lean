import S4Lean.Packed

#print axioms Sigma4.moment2
#print axioms Sigma4.quadratic_weight_bound
#print axioms Sigma4.cost_of_flips
#print axioms Sigma4.Forest.forest_collision
#print axioms Sigma4.Witness.sound
#print axioms Sigma4.Packed.noninj_of_check

example (m p : Array String) (h : Sigma4.Packed.checkText m p = true) :
    ¬ Function.Injective (fun n : {n : ℕ // 0 < n} => ∑ d ∈ n.val.divisors, d ^ 4) :=
  Sigma4.Packed.noninj_of_check m p h
