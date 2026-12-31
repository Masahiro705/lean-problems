import GaussSecond.Classical

/-! Statement checks for the class-group route. Only the indicated hypotheses are allowed. -/

open GaussSecond.ClassicalProof

section General
variable (D : ℤ) [Fact (∀ z : ℤ, z^2 ≠ D)]

noncomputable example : CommGroup (Classes D) := inferInstance
example : Finite (Classes D) := inferInstance

example (F G : Primitive D) : cls F = cls G ↔
    ∃ m : GaussSecond.ClassicalProof.M, m.det = 1 ∧ F.f.act m = G.f := cls_eq

example (F : Primitive D) :
    cls F ^ 2 = 1 ↔ ∃ R : GaussSecond.ClassicalProof.M, R.det = -1 ∧ F.f.act R = F.f :=
  two_torsion_iff F

example : 2 * Nat.card {C : Classes D // C ^ 2 = 1} =
    2 ^ D.natAbs.primeFactors.card * (if D%4=3 ∨ 8 ∣ D then 2 else 1) :=
  ambiguous_count

example : 2 * Nat.card (Set.range (completeCharacter D)) ≤ Nat.card (CharacterVector D) :=
  complete_limit

example {A : Type*} [CommGroup A] (χ : Classes D →* A) (h : ∀ x, χ x ^ 2 = 1) :
    2 * Nat.card (Set.range χ) ≤
    2 ^ D.natAbs.primeFactors.card * (if D%4=3 ∨ 8 ∣ D then 2 else 1) :=
  genus_limit χ h
end General

section Reciprocity
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

example (hp : p ≠ 2) (hq : q ≠ 2) (hne : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1 : ℤ) ^ (p/2*(q/2)) :=
  quadratic_reciprocity hp hq hne

example (hp : p ≠ 2) (hq : q ≠ 2) (hne : p ≠ q) :
    legendreSym q (if p%4=1 then (p:ℤ) else -(p:ℤ)) = legendreSym p q :=
  signed_reciprocity hp hq hne

example (hp : p ≠ 2) {N : ℕ} (ho : ¬2 ∣ N) (hn : ¬p ∣ N)
    (hs : IsSquare (signedPrime p : ZMod N)) : legendreSym p N = 1 :=
  one_way hp ho hn hs

example (hp : p%2=1) : IsSquare (-1 : ZMod p) ↔ p%4=1 := square_neg_one_iff hp
example (hp : p%2=1) : IsSquare (2 : ZMod p) ↔ p%8=1 ∨ p%8=7 := square_two_iff hp
example (hp : p%2=1) : IsSquare (-2 : ZMod p) ↔ p%8=1 ∨ p%8=3 := square_neg_two_iff hp
end Reciprocity

/-! Numerical regressions are corollaries of the general theorem, with a proof
of nonsquareness. No enumerated class table is an input to the proof. -/
private theorem negative_test (D : ℤ) (hn : D < 0) (n : ℕ) (he : characterCount D = 2*n) :
    let : Fact (∀ z : ℤ, z^2 ≠ D) := ⟨fun z => ne_of_gt (hn.trans_le (sq_nonneg z))⟩
    Nat.card (Ambiguous D) = n := by
  let : Fact (∀ z : ℤ, z^2 ≠ D) := ⟨fun z => ne_of_gt (hn.trans_le (sq_nonneg z))⟩
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (ambiguous_count.trans he)

private theorem count_1 : characterCount (-1) = 2*1 := by
  rw [characterCount, show (-1:ℤ).natAbs = 1 by decide,
      Nat.primeFactors_one]
  decide

example := negative_test (-1) (by decide) 1 count_1
private theorem count_5 : characterCount (-5) = 2*2 := by
  rw [characterCount, show (-5:ℤ).natAbs = 5 by decide,
      (show Nat.Prime 5 by decide).primeFactors]
  decide

example := negative_test (-5) (by decide) 2 count_5
private theorem count_12 : characterCount (-12) = 2*2 := by
  rw [characterCount, show (-12:ℤ).natAbs = 2^2*3 by decide,
      Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_prime_pow (by decide) Nat.prime_two, Nat.prime_three.primeFactors]
  decide

example := negative_test (-12) (by decide) 2 count_12
private theorem count_16 : characterCount (-16) = 2*2 := by
  rw [characterCount, show (-16:ℤ).natAbs = 2^4 by decide,
      Nat.primeFactors_prime_pow (by decide) Nat.prime_two]
  decide

example := negative_test (-16) (by decide) 2 count_16
private theorem count_161 : characterCount (-161) = 2*4 := by
  rw [characterCount, show (-161:ℤ).natAbs = 7*23 by decide,
      Nat.primeFactors_mul (by decide) (by decide), (show Nat.Prime 7 by decide).primeFactors, (show Nat.Prime 23 by decide).primeFactors]
  decide

example := negative_test (-161) (by decide) 4 count_161

section Positive
-- A nonsquare that is not squarefree and the determinant of the three-form example.
local instance : Fact (∀ z : ℤ, z^2 ≠ 8) := ⟨by
  intro z
  by_cases h : -2 ≤ z ∧ z ≤ 2
  · nlinarith
  · push Not at h
    by_cases e : -2 ≤ z
    · nlinarith [show z ≥ 3 by omega]
    · nlinarith [show z ≤ -3 by omega]⟩

private theorem count_8 : characterCount (8) = 2*2 := by
  rw [characterCount, show (8:ℤ).natAbs = 2^3 by decide,
      Nat.primeFactors_prime_pow (by decide) Nat.prime_two]
  decide

example : Nat.card (Ambiguous 8) = 2 :=
  Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (ambiguous_count.trans count_8)

local instance : Fact (∀ z : ℤ, z^2 ≠ 77) :=
  ⟨pair_nonsquare (p:=7) (q:=11) (by decide) (by decide) (by decide)⟩

private theorem count_77 : characterCount (77) = 2*2 := by
  rw [characterCount, show (77:ℤ).natAbs = 7*11 by decide,
      Nat.primeFactors_mul (by decide) (by decide), (show Nat.Prime 7 by decide).primeFactors, (show Nat.Prime 11 by decide).primeFactors]
  decide

example : Nat.card (Ambiguous 77) = 2 :=
  Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (ambiguous_count.trans count_77)
end Positive

#print axioms GaussSecond.ClassicalProof.Form.Proper.disc_eq
#print axioms GaussSecond.ClassicalProof.Form.Proper.prim
#print axioms GaussSecond.ClassicalProof.Form.Proper.refl
#print axioms GaussSecond.ClassicalProof.Form.Proper.similar
#print axioms GaussSecond.ClassicalProof.Form.Proper.symm
#print axioms GaussSecond.ClassicalProof.Form.Proper.trans
#print axioms GaussSecond.ClassicalProof.Form.a_ne
#print axioms GaussSecond.ClassicalProof.Form.act_mul
#print axioms GaussSecond.ClassicalProof.Form.act_one
#print axioms GaussSecond.ClassicalProof.Form.auto_act
#print axioms GaussSecond.ClassicalProof.Form.auto_det
#print axioms GaussSecond.ClassicalProof.Form.auto_inj
#print axioms GaussSecond.ClassicalProof.Form.auto_mul
#print axioms GaussSecond.ClassicalProof.Form.auto_one
#print axioms GaussSecond.ClassicalProof.Form.auto_reflect
#print axioms GaussSecond.ClassicalProof.Form.auto_surj
#print axioms GaussSecond.ClassicalProof.Form.disc_act
#print axioms GaussSecond.ClassicalProof.Form.mem_vec
#print axioms GaussSecond.ClassicalProof.Form.norm_vec
#print axioms GaussSecond.ClassicalProof.Form.proper_of_similar
#print axioms GaussSecond.ClassicalProof.Form.vec_mem
#print axioms GaussSecond.ClassicalProof.M.adj_mul
#print axioms GaussSecond.ClassicalProof.M.det_adj
#print axioms GaussSecond.ClassicalProof.M.det_mul
#print axioms GaussSecond.ClassicalProof.M.det_one
#print axioms GaussSecond.ClassicalProof.M.mul_adj
#print axioms GaussSecond.ClassicalProof.M.mul_def
#print axioms GaussSecond.ClassicalProof.M.one_def
#print axioms GaussSecond.ClassicalProof.Primitive.avoid
#print axioms GaussSecond.ClassicalProof.Primitive.ext
#print axioms GaussSecond.ClassicalProof.Primitive.move
#print axioms GaussSecond.ClassicalProof.Similar.mul
#print axioms GaussSecond.ClassicalProof.Similar.refl
#print axioms GaussSecond.ClassicalProof.Similar.symm
#print axioms GaussSecond.ClassicalProof.Similar.trans
#print axioms GaussSecond.ClassicalProof.ambiguous_count
#print axioms GaussSecond.ClassicalProof.ambiguous_iff
#print axioms GaussSecond.ClassicalProof.avoid
#print axioms GaussSecond.ClassicalProof.character_sq
#print axioms GaussSecond.ClassicalProof.character_value
#print axioms GaussSecond.ClassicalProof.character_vector_card
#print axioms GaussSecond.ClassicalProof.cls_conjugate
#print axioms GaussSecond.ClassicalProof.cls_eq
#print axioms GaussSecond.ClassicalProof.cls_mul
#print axioms GaussSecond.ClassicalProof.cls_principal
#print axioms GaussSecond.ClassicalProof.cls_repr
#print axioms GaussSecond.ClassicalProof.cls_surj
#print axioms GaussSecond.ClassicalProof.coeff_primitive
#print axioms GaussSecond.ClassicalProof.complete_eq_iff
#print axioms GaussSecond.ClassicalProof.complete_limit
#print axioms GaussSecond.ClassicalProof.complete_square
#print axioms GaussSecond.ClassicalProof.concordant
#print axioms GaussSecond.ClassicalProof.concordant_lat
#print axioms GaussSecond.ClassicalProof.count_by_classes
#print axioms GaussSecond.ClassicalProof.diagonal
#print axioms GaussSecond.ClassicalProof.dyadicCharacter_sq
#print axioms GaussSecond.ClassicalProof.dyadicCharacter_value
#print axioms GaussSecond.ClassicalProof.dyadic_product
#print axioms GaussSecond.ClassicalProof.first_one
#print axioms GaussSecond.ClassicalProof.genus_limit
#print axioms GaussSecond.ClassicalProof.inverse_lat
#print axioms GaussSecond.ClassicalProof.marks_per_class
#print axioms GaussSecond.ClassicalProof.mem_dyadicPlaces
#print axioms GaussSecond.ClassicalProof.minus_one_congruence
#print axioms GaussSecond.ClassicalProof.minus_one_of_one
#print axioms GaussSecond.ClassicalProof.minus_one_of_three
#print axioms GaussSecond.ClassicalProof.minus_two_congruence
#print axioms GaussSecond.ClassicalProof.minus_two_positive
#print axioms GaussSecond.ClassicalProof.mirror_act
#print axioms GaussSecond.ClassicalProof.normal_count
#print axioms GaussSecond.ClassicalProof.normal_count_pair
#print axioms GaussSecond.ClassicalProof.normal_count_signed
#print axioms GaussSecond.ClassicalProof.normal_fiber
#print axioms GaussSecond.ClassicalProof.normal_unique
#print axioms GaussSecond.ClassicalProof.normalize
#print axioms GaussSecond.ClassicalProof.odd_place_dvd
#print axioms GaussSecond.ClassicalProof.odd_place_prime
#print axioms GaussSecond.ClassicalProof.of_root
#print axioms GaussSecond.ClassicalProof.one_way
#print axioms GaussSecond.ClassicalProof.opposite_sign
#print axioms GaussSecond.ClassicalProof.pair_limit
#print axioms GaussSecond.ClassicalProof.pair_nonsquare
#print axioms GaussSecond.ClassicalProof.pell_negative
#print axioms GaussSecond.ClassicalProof.pell_reps
#print axioms GaussSecond.ClassicalProof.prime_character
#print axioms GaussSecond.ClassicalProof.prime_limit
#print axioms GaussSecond.ClassicalProof.principal_lat
#print axioms GaussSecond.ClassicalProof.projection_limit
#print axioms GaussSecond.ClassicalProof.quadratic_reciprocity
#print axioms GaussSecond.ClassicalProof.reflect_sq
#print axioms GaussSecond.ClassicalProof.scale_mul
#print axioms GaussSecond.ClassicalProof.scale_one
#print axioms GaussSecond.ClassicalProof.signed_leading
#print axioms GaussSecond.ClassicalProof.signed_nonsquare
#print axioms GaussSecond.ClassicalProof.signed_reciprocity
#print axioms GaussSecond.ClassicalProof.square_neg_one_iff
#print axioms GaussSecond.ClassicalProof.square_neg_two_iff
#print axioms GaussSecond.ClassicalProof.square_two_iff
#print axioms GaussSecond.ClassicalProof.three_forms
#print axioms GaussSecond.ClassicalProof.trivial_of_limit
#print axioms GaussSecond.ClassicalProof.two_congruence
#print axioms GaussSecond.ClassicalProof.two_positive
#print axioms GaussSecond.ClassicalProof.two_torsion_iff
#print axioms GaussSecond.ClassicalProof.unitary_card
#print axioms GaussSecond.ClassicalProof.unitary_finite
