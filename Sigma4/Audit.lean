import S4Lean.Packed

#print axioms Sigma4.ATG.restrict
#print axioms Sigma4.ATG.blocks
#print axioms Sigma4.ATG.diagonal
#print axioms Sigma4.ATG.conditional
#print axioms Sigma4.ATG.quadratic
#print axioms Sigma4.ATG.theta_shift
#print axioms Sigma4.ATG.theta_bound
#print axioms Sigma4.ATG.collision
#print axioms Sigma4.Forest.triple_moment
#print axioms Sigma4.repeated_moment
#print axioms Sigma4.Witness.moment
#print axioms Sigma4.Witness.select
#print axioms Sigma4.PrimeTable.bases
#print axioms Sigma4.sparse_collision
#print axioms Sigma4.Witness.sound
#print axioms Sigma4.Packed.noninj_of_check

example (m p : Array String) (h : Sigma4.Packed.checkText m p = true) :
    ¬ Function.Injective (fun n : {n : ℕ // 0 < n} => ∑ d ∈ n.val.divisors, d ^ 4) :=
  Sigma4.Packed.noninj_of_check m p h
