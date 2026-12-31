import S4Lean.Packed

#print axioms Sigma4.Short.integer_amgm
#print axioms Sigma4.Short.weighted_collision
#print axioms Sigma4.Short.coordinate_collision
#print axioms Sigma4.repeated_moment
#print axioms Sigma4.Forest.forest_collision
#print axioms Sigma4.Witness.weight_bound
#print axioms Sigma4.Witness.select
#print axioms Sigma4.PrimeTable.bases
#print axioms Sigma4.Witness.sound
#print axioms Sigma4.Packed.noninj_of_check

example (m p : Array String) (h : Sigma4.Packed.checkText m p = true) :
    ¬ Function.Injective (fun n : {n : ℕ // 0 < n} => ∑ d ∈ n.val.divisors, d ^ 4) :=
  Sigma4.Packed.noninj_of_check m p h
