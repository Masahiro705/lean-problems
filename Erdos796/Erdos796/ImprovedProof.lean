module

public import Erdos796.FullProof
public import Erdos796.MertensLower
public import Erdos796.MertensSharper
public import Erdos796.MertensApprox
public import Gamma796

@[expose] public section

/-!
# Erdős #796 with the refined variational constant

The original asymptotic assembly is shared with FullProof. Uniqueness
transfers both the sharper bounds and the effective approximation of Γ
to any constant satisfying the statement of the problem. The approximation
uses rational offsets from 1 + M. The explicit interval for the full
constant is rational at both ends.
-/

namespace Erdos796

open Filter Topology

/-- The asymptotic determines one and only one constant. -/
theorem hasSecondOrderConstant_iff (c : ℝ) :
    HasSecondOrderConstant c ↔ c = 1 + Mertens.M + Gamma := by
  constructor
  · intro hc
    exact tendsto_nhds_unique hc hasSecondOrderConstant
  · rintro rfl
    exact hasSecondOrderConstant

/-- The cofactor term can be replaced by a series of computable nonnegative
rational increments, without changing the limit of the normalized error. -/
theorem hasSecondOrderConstant_series :
    HasSecondOrderConstant
      (1 + Mertens.M + ∑' k, (Enumeration.increment k : ℝ)) := by
  rw [← Enumeration.Gamma_eq_series]
  exact hasSecondOrderConstant

/-- A characterization of the answer using only M and finite rational
computations. No claim about the rate of convergence in n is required. -/
theorem hasSecondOrderConstant_iff_approximations (c : ℝ) :
    HasSecondOrderConstant c ↔
      ∀ t : ℕ, 0 < t →
        0 < c - (1 + Mertens.M + (Enumeration.approx t : ℝ)) ∧
        c - (1 + Mertens.M + (Enumeration.approx t : ℝ)) < 1 / (t : ℝ) := by
  rw [hasSecondOrderConstant_iff, ← sub_eq_iff_eq_add', Enumeration.eq_Gamma_iff]
  simp only [sub_sub]

/-- Preserve the sharper interval relative to the Meissel–Mertens shift. -/
theorem secondOrderConstant_bounds :
    1 + Mertens.M + 99669818685162109 / 157219998774599250 <
      1 + Mertens.M + Gamma ∧
    1 + Mertens.M + Gamma < 1 + Mertens.M + 31 / 8 :=
  ⟨add_lt_add_right lower_improved _, add_lt_add_right Gamma_lt_31_div_8 _⟩

/-- A fully rational enclosure, using both sides of the Mertens estimate. -/
theorem secondOrderConstant_rational_bounds :
    (17 : ℝ) / 10 < 1 + Mertens.M + Gamma ∧
    1 + Mertens.M + Gamma < 27 / 5 := by
  constructor
  · linarith only [seven_hundredths_le_mertensM, secondOrderConstant_bounds.1]
  · linarith only [mertensM_lt_twenty_one_fortieths, secondOrderConstant_bounds.2]

/-- The strengthened answer to Erdős #796 with the same g₃, leading term
and scale as the original problem, and an explicit interval for its unique
constant. -/
theorem erdosProblem796_improved :
    ∃! c : ℝ, HasSecondOrderConstant c ∧ 17 / 10 < c ∧ c < 27 / 5 := by
  refine ⟨1 + Mertens.M + Gamma, ⟨hasSecondOrderConstant,
    secondOrderConstant_rational_bounds⟩, ?_⟩
  exact fun c hc => (hasSecondOrderConstant_iff c).mp hc.1

/-- Consequently g₃ itself lies strictly between the two explicit
asymptotic envelopes for all sufficiently large natural numbers. -/
theorem g3_eventually_between :
    ∀ᶠ n : ℕ in atTop,
      leadingTerm n + 17 / 10 * secondOrderScale n < (g3 n : ℝ) ∧
      (g3 n : ℝ) < leadingTerm n + 27 / 5 * secondOrderScale n := by
  have h := hasSecondOrderConstant
  unfold HasSecondOrderConstant at h
  filter_upwards [eventually_ge_atTop 2,
    h.eventually_const_lt secondOrderConstant_rational_bounds.1,
    h.eventually_lt_const secondOrderConstant_rational_bounds.2] with n hn lo hi
  have hlog := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
  have hscale : 0 < secondOrderScale n := div_pos (by positivity) hlog
  exact ⟨by linarith only [(lt_div_iff₀ hscale).mp lo],
    by linarith only [(div_lt_iff₀ hscale).mp hi]⟩

/-- A rational enclosure of the full second-order constant, using the
certified series for the Meissel--Mertens constant. -/
theorem secondOrderConstant_certified_bounds :
    (189495 : ℝ)/100000 < 1 + Mertens.M + Gamma ∧
    1 + Mertens.M + Gamma < 5137/1000 := by
  constructor
  · linarith only [mertens_certified_bounds.1, secondOrderConstant_bounds.1]
  · linarith only [mertens_certified_bounds.2, secondOrderConstant_bounds.2]

theorem erdosProblem796_certified :
    ∃! c : ℝ, HasSecondOrderConstant c ∧ 189495/100000 < c ∧ c < 5137/1000 := by
  refine ⟨1 + Mertens.M + Gamma, ⟨hasSecondOrderConstant,
    secondOrderConstant_certified_bounds⟩, ?_⟩
  exact fun c hc => (hasSecondOrderConstant_iff c).mp hc.1

theorem g3_eventually_between_certified :
    ∀ᶠ n : ℕ in atTop,
      leadingTerm n + 189495 / 100000 * secondOrderScale n < (g3 n : ℝ) ∧
      (g3 n : ℝ) < leadingTerm n + 5137 / 1000 * secondOrderScale n := by
  have h := hasSecondOrderConstant
  unfold HasSecondOrderConstant at h
  filter_upwards [eventually_ge_atTop 2,
    h.eventually_const_lt secondOrderConstant_certified_bounds.1,
    h.eventually_lt_const secondOrderConstant_certified_bounds.2] with n hn lo hi
  have hlog := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
  have hscale : 0 < secondOrderScale n := div_pos (by positivity) hlog
  exact ⟨by linarith only [(lt_div_iff₀ hscale).mp lo],
    by linarith only [(div_lt_iff₀ hscale).mp hi]⟩

/-- A rational approximation of the full constant, with no real constants
in the algorithm. The large finite optima need not be efficient to compute. -/
def secondOrderApprox (t : ℕ) : ℚ :=
  1 + MertensNumerics.mertensApprox (8*t) + Envelope.approx (2*t)

/-- The new executable evaluator returns precisely the old rational output. -/
theorem secondOrderApprox_eq_reference (t : ℕ) :
    secondOrderApprox t =
      1 + MertensNumerics.mertensApprox (8*t) + Enumeration.approx (2*t) := by
  simp [secondOrderApprox, Envelope.approx_eq]

theorem secondOrderApprox_spec {t : ℕ} (ht : 0 < t) :
    |(secondOrderApprox t : ℝ) - (1 + Mertens.M + Gamma)| < 1 / (t:ℝ) := by
  have hm := MertensNumerics.mertensApprox_error (8*t) (by omega)
  have hg := Envelope.approx_spec (t:=2*t) (by omega)
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have he : (4:ℝ) / ((8*t:ℕ):ℝ) = 1/(2*(t:ℝ)) := by push_cast; ring
  rw [he] at hm
  push_cast at hg
  unfold secondOrderApprox
  push_cast
  rw [abs_lt]
  have hhalf : (1:ℝ)/(2*(t:ℝ)) < 1/(t:ℝ) := by
    apply one_div_lt_one_div_of_lt ht'
    linarith
  constructor <;> linarith [hm.1,hm.2,hg.1,hg.2]

end Erdos796

