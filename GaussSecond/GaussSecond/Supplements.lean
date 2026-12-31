import GaussSecond.EvenPell
import GaussSecond.Eight
import GaussSecond.Small

/-!
# The supplementary laws (Disquisitiones arithmeticae, art. 262)

The small determinants give the necessary congruences. For sufficiency use
the negative principal form, the forms with leading coefficient eight, and
the form (p, 0, −2) in the remaining case p ≡ 3 mod 8.
-/

namespace GaussSecond

private theorem square_of_symbol_one {p : ℕ} [Fact p.Prime] {a : ℤ}
    (h : legendreSym p a = 1) : IsSquare (a : ZMod p) := by
  have ha : (a : ZMod p) ≠ 0 := (legendreSym.eq_zero_iff p a).not.mp (h ▸ one_ne_zero)
  exact (legendreSym.eq_one_iff p ha).mp h

theorem square_neg_one_iff {p : ℕ} [Fact p.Prime] (hp : p % 2 = 1) :
    IsSquare (-1 : ZMod p) ↔ p % 4 = 1 := by
  constructor
  · intro h
    have := neg_one_necessary h
    omega
  · intro h
    simpa using square_of_symbol_one (minus_one_of_one h)

theorem square_two_iff {p : ℕ} [Fact p.Prime] (hp : p % 2 = 1) :
    IsSquare (2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 7 := by
  refine ⟨two_necessary hp, fun h => ?_⟩
  simpa using square_of_symbol_one (two_of_one_seven h)

theorem square_neg_two_iff {p : ℕ} [Fact p.Prime] (hp : p % 2 = 1) :
    IsSquare (-2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 3 := by
  refine ⟨neg_two_necessary hp, ?_⟩
  rintro (h|h)
  · have hm := (square_neg_one_iff hp).mpr (by omega)
    have ht := (square_two_iff hp).mpr (.inl h)
    simpa using hm.mul ht
  · exact minus_two_of_three Fact.out h (fun hm => neg_one_necessary hm (by omega))

end GaussSecond
