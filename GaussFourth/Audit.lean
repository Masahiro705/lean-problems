import GaussFourth

open Finset GaussFourth

example (P : Finset PrimeNat) (ho : ∀ p ∈ P, p.val ≠ 2) :
    (∏ p ∈ P, legendreSym p.val
      (((∏ q ∈ P, q.val) / p.val : ℕ) : ℤ)) =
    (-1 : ℤ)^((P.filter (fun p => p.val % 4 = 3)).card *
      ((P.filter (fun p => p.val % 4 = 3)).card - 1) / 2) :=
  section32 P ho

example {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1 : ℤ)^(p/2 * (q/2)) :=
  GaussFourth.quadratic_reciprocity hp hq hpq

#print axioms GaussFourth.cofactor_eq_div
#print axioms GaussFourth.cofactor_mul
#print axioms GaussFourth.cofactor_nonzero
#print axioms GaussFourth.coprime_modulus
#print axioms GaussFourth.crt_product
#print axioms GaussFourth.factor_at_one
#print axioms GaussFourth.modulus_mod_four
#print axioms GaussFourth.modulus_odd
#print axioms GaussFourth.modulus_pos
#print axioms GaussFourth.phase_modulus
#print axioms GaussFourth.prime_evaluation
#print axioms GaussFourth.prime_twist
#print axioms GaussFourth.section32
#print axioms GaussFourth.section32_half
#print axioms GaussFourth.section33
#print axioms GaussFourth.sum_comp_mul_sq
#print axioms GaussFourth.sum_exponent
#print axioms IsPrimitiveRoot.sum_pow_sq_eq_prod_Icc
#print axioms IsPrimitiveRoot.sum_pow_sq_eq_prod_odd
#print axioms ZMod.bijective_crtCrossMap
#print axioms ZMod.castHom_fst_crtCrossMap
#print axioms ZMod.castHom_snd_crtCrossMap
#print axioms ZMod.conj_mul_quadGaussSum_of_odd
#print axioms ZMod.crtCrossMap_def
#print axioms ZMod.crtCrossMap_twisted_sq
#print axioms ZMod.finEquiv_apply
#print axioms ZMod.finEquiv_symm_apply_val
#print axioms ZMod.prod_val_eq_prod_range
#print axioms ZMod.quadGaussSum_def
#print axioms ZMod.quadGaussSum_eq_sum_stdAddChar
#print axioms ZMod.quadGaussSum_mul_coprime
#print axioms ZMod.quadGaussSum_one_of_odd_eq_I_pow
#print axioms ZMod.quadGaussSum_one_right
#print axioms ZMod.quadGaussSum_zero_left
#print axioms ZMod.quadGaussSum_zero_right
#print axioms ZMod.stdAddChar_crtCrossMap
#print axioms ZMod.sum_val_eq_sum_range
#print axioms GaussFourth.quadratic_reciprocity
#print axioms GaussFourth.original_example
