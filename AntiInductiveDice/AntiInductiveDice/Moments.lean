import AntiInductiveDice.Fourier

namespace AntiInductiveDice

/-- The moment numerator counts labelled faces, including repetitions. -/
def momentSum (k : ℕ) : ℤ :=
  ∑ a : Fin 6, ∑ b : Fin 6, (roundDelta (a,b))^k

theorem five_moments :
    momentSum 1 = 0 ∧ momentSum 2 = 366 ∧ momentSum 3 = -18 ∧
    momentSum 4 = 7698 ∧ momentSum 5 = 30 := by
  norm_num [momentSum, Fin.sum_univ_succ, roundDelta, step, dieA, dieB]

def moment (k : ℕ) : ℚ := (momentSum k : ℚ) / 36

/-- Algebraic evaluation only. The analytic remainder is treated in the note. -/
def relativeCorrection (v m₃ m₄ m₅ : ℚ) : ℚ :=
  let a := -m₃ / 6
  let b := (m₅ - 10*v*m₃) / 120
  let d := (m₄ - 3*v^2) / 24
  (3/v)*(b/a - 1/12) + 15*d/v^2 - 105*a^2/(6*v^3)

theorem correction_value :
    relativeCorrection (moment 2) (moment 3) (moment 4) (moment 5) =
      1666737/1815848 := by
  obtain ⟨_,h2,h3,h4,h5⟩ := five_moments
  norm_num [relativeCorrection, moment, h2,h3,h4,h5]

end AntiInductiveDice
