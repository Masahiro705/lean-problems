import GaussSecond

/-! Typecheck the exact public statements independently of the proof bodies. -/

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

example (hp : p ≠ 2) (hq : q ≠ 2) (h : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1 : ℤ) ^ (p / 2 * (q / 2)) :=
  GaussSecond.quadratic_reciprocity hp hq h

example (hp : p ≠ 2) (hq : q ≠ 2) (h : p ≠ q) :
    legendreSym q (if p % 4 = 1 then (p:ℤ) else -(p:ℤ)) = legendreSym p q :=
  GaussSecond.signed_reciprocity hp hq h

example (hp : p ≠ 2) {M : ℕ} (ho : ¬2 ∣ M) (hn : ¬p ∣ M)
    (hs : IsSquare (GaussSecond.signedPrime p : ZMod M)) : legendreSym p M = 1 :=
  GaussSecond.one_way hp ho hn hs

example (hp : p % 2 = 1) : IsSquare (-1 : ZMod p) ↔ p % 4 = 1 :=
  GaussSecond.square_neg_one_iff hp

example (hp : p % 2 = 1) : IsSquare (2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 7 :=
  GaussSecond.square_two_iff hp

example (hp : p % 2 = 1) : IsSquare (-2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 3 :=
  GaussSecond.square_neg_two_iff hp

example {C A : Type*} [CommGroup C] [CommGroup A] [Finite C] (χ : C →* A)
    (h : ∀ x, χ x ^ 2 = 1) :
    Nat.card (Set.range χ) ≤ Nat.card {x : C // x ^ 2 = 1} :=
  GaussSecond.genus_bound χ h


#print axioms GaussSecond.at_most_two
#print axioms GaussSecond.both_three
#print axioms GaussSecond.compose
#print axioms GaussSecond.descent
#print axioms GaussSecond.diagonal_pair
#print axioms GaussSecond.diagonal_pell
#print axioms GaussSecond.diagonal_pell_of_mod
#print axioms GaussSecond.eval_product
#print axioms GaussSecond.even_diagonal_pell
#print axioms GaussSecond.first_one
#print axioms GaussSecond.form_tower
#print axioms GaussSecond.genus_bound
#print axioms GaussSecond.genus_one
#print axioms GaussSecond.genus_two
#print axioms GaussSecond.minus_one_of_one
#print axioms GaussSecond.minus_one_of_three
#print axioms GaussSecond.minus_two_of_three
#print axioms GaussSecond.mixed_form
#print axioms GaussSecond.neg_one_necessary
#print axioms GaussSecond.neg_two_necessary
#print axioms GaussSecond.negative_pell
#print axioms GaussSecond.norm_power
#print axioms GaussSecond.odd_order
#print axioms GaussSecond.on_factors
#print axioms GaussSecond.one_way
#print axioms GaussSecond.power_principal
#print axioms GaussSecond.prime_cast_ne_zero
#print axioms GaussSecond.principal_action
#print axioms GaussSecond.quadratic_reciprocity
#print axioms GaussSecond.reduction_pigeonhole
#print axioms GaussSecond.represented_root
#print axioms GaussSecond.root_int
#print axioms GaussSecond.root_of_dvd
#print axioms GaussSecond.same_character
#print axioms GaussSecond.signed_reciprocity
#print axioms GaussSecond.small_rep
#print axioms GaussSecond.split_two
#print axioms GaussSecond.square_count
#print axioms GaussSecond.square_fiber
#print axioms GaussSecond.square_neg_one_iff
#print axioms GaussSecond.square_neg_two_iff
#print axioms GaussSecond.square_two_iff
#print axioms GaussSecond.tower_compose
#print axioms GaussSecond.two_necessary
#print axioms GaussSecond.two_of_one_seven
