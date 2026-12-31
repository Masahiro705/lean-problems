import GaussSecond.Classical.Six
import GaussSecond.Classical.Eight

/-! The three supplementary laws using the proper class group throughout. -/
namespace GaussSecond.ClassicalProof

variable {p : ℕ} [Fact p.Prime]

private theorem square_of_one {a : ℤ} (h : legendreSym p a = 1) :
    IsSquare (a : ZMod p) := by
  have ha : (a : ZMod p) ≠ 0 := (legendreSym.eq_zero_iff p a).not.mp (h ▸ one_ne_zero)
  exact (legendreSym.eq_one_iff p ha).mp h

theorem square_neg_one_iff (ho : p%2=1) : IsSquare (-1 : ZMod p) ↔ p%4=1 := by
  refine ⟨minus_one_congruence ho, fun h => ?_⟩
  simpa using square_of_one (minus_one_of_one h)

theorem square_two_iff (ho : p%2=1) : IsSquare (2 : ZMod p) ↔ p%8=1 ∨ p%8=7 := by
  refine ⟨two_congruence ho, fun h => ?_⟩
  simpa using square_of_one (two_positive h)

theorem square_neg_two_iff (ho : p%2=1) : IsSquare (-2 : ZMod p) ↔ p%8=1 ∨ p%8=3 := by
  refine ⟨minus_two_congruence ho, ?_⟩
  rintro (h|h)
  · have hm := (square_neg_one_iff ho).mpr (by omega)
    have ht := (square_two_iff ho).mpr (.inl h)
    simpa using hm.mul ht
  · apply minus_two_positive h
    apply (legendreSym.eq_neg_one_iff p).mpr
    simpa using (square_neg_one_iff ho).not.mpr (by omega)

end GaussSecond.ClassicalProof
