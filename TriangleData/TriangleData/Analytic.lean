module

public import TriangleData.Basic

/-!
# The scalar part of the characterization

Here the six real numbers are independent. A pair of metric identities gives
one projection by addition. Completing a square then recovers the positive
sine ratio. Its sign and the cosine of the remaining angle remove the
supplementary-angle ambiguity, so no angle sum is assumed in this direction.
-/

@[expose] public section
noncomputable section
namespace TriangleData

open Real

/-- The two cosine systems are equivalent by polynomial elimination alone.
Only cancellation of the nonzero side lengths uses the hypotheses. -/
theorem first_iff_second (d : Data) (h : d.Valid) : d.First ↔ d.Second := by
  constructor
  · rintro ⟨pa, pb, pc⟩
    refine ⟨?_, ?_, ?_⟩
    · linear_combination d.a * pa - d.b * pb - d.c * pc
    · linear_combination d.b * pb - d.c * pc - d.a * pa
    · linear_combination d.c * pc - d.a * pa - d.b * pb
  · rintro ⟨ma, mb, mc⟩
    refine ⟨?_, ?_, ?_⟩
    · apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) h.ha.ne')
      linear_combination -mb - mc
    · apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) h.hb.ne')
      linear_combination -mc - ma
    · apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) h.hc.ne')
      linear_combination -ma - mb

private theorem sine_pair {a b c A B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hA : 0 < sin A) (hB : 0 < sin B)
    (m : a ^ 2 = b ^ 2 + c ^ 2 - 2 * b * c * cos A)
    (p : c = a * cos B + b * cos A) :
    a / sin A = b / sin B := by
  apply (div_eq_div_iff hA.ne' hB.ne').mpr
  apply (sq_eq_sq₀ (mul_pos ha hB).le (mul_pos hb hA).le).mp
  rw [p] at m
  linear_combination m + a ^ 2 * sin_sq_add_cos_sq B - b ^ 2 * sin_sq_add_cos_sq A

private theorem common_scale (d : Data) (h : d.Valid) (s : d.Sine) :
    ∃ k : ℝ, 0 < k ∧ d.a = k * sin d.A ∧ d.b = k * sin d.B ∧ d.c = k * sin d.C := by
  have sa := sin_pos_of_pos_of_lt_pi h.hA h.hAπ
  have sb := sin_pos_of_pos_of_lt_pi h.hB h.hBπ
  have sc := sin_pos_of_pos_of_lt_pi h.hC h.hCπ
  exact ⟨d.b / sin d.B, div_pos h.hb sb, (div_eq_iff sa.ne').mp s.1,
    (div_eq_iff sb.ne').mp rfl, (div_eq_iff sc.ne').mp s.2.symm⟩

/-- The projection equations determine both sine and cosine of the last
angle. In particular the angle sum is a conclusion here. -/
private theorem recover_sum (d : Data) (h : d.Valid) (p : d.First) (s : d.Sine) :
    d.Sum := by
  obtain ⟨k, hk, ea, eb, ec⟩ := common_scale d h s
  obtain ⟨pa, _, pc⟩ := p
  rw [ea, eb, ec] at pa pc
  have hs : sin d.C = sin (d.A + d.B) := by
    apply mul_left_cancel₀ hk.ne'
    rw [sin_add]
    linear_combination pc
  have hlt : d.A + d.B < π := by
    by_contra! hn
    have hneg : sin (π - (d.A + d.B)) ≤ 0 :=
      sin_nonpos_of_nonpos_of_neg_pi_le (by linarith only [hn])
        (by linarith only [h.hAπ, h.hBπ])
    rw [sin_pi_sub, ← hs] at hneg
    exact (sin_pos_of_pos_of_lt_pi h.hC h.hCπ).not_ge hneg
  have hp : sin d.A = sin d.B * cos d.C + sin d.C * cos d.B := by
    apply mul_left_cancel₀ hk.ne'
    linear_combination pa
  rw [hs, sin_add] at hp
  have hc : cos d.C = cos (π - (d.A + d.B)) := by
    apply mul_left_cancel₀ (sin_pos_of_pos_of_lt_pi h.hB h.hBπ).ne'
    rw [cos_pi_sub, cos_add]
    linear_combination -hp - sin d.A * sin_sq_add_cos_sq d.B
  have he : d.C = π - (d.A + d.B) := injOn_cos ⟨h.hC.le, h.hCπ.le⟩
    ⟨sub_nonneg.mpr hlt.le, sub_le_self _ (add_pos h.hA h.hB).le⟩ hc
  unfold Data.Sum
  linarith only [he]

private theorem projection {A B C : ℝ} (hs : A + B + C = π) :
    sin A = sin B * cos C + sin C * cos B := by
  rw [show A = π - (B + C) by linarith only [hs], sin_pi_sub, sin_add, mul_comm (cos B)]

/-- The angle sum is needed only on the sine side of the equivalence. -/
theorem second_iff_sine (d : Data) (h : d.Valid) : d.Second ↔ d.Sum ∧ d.Sine := by
  constructor
  · intro m
    have p := (first_iff_second d h).mpr m
    have sa := sin_pos_of_pos_of_lt_pi h.hA h.hAπ
    have sb := sin_pos_of_pos_of_lt_pi h.hB h.hBπ
    have sc := sin_pos_of_pos_of_lt_pi h.hC h.hCπ
    have s : d.Sine :=
      ⟨sine_pair h.ha h.hb sa sb m.1 p.2.2, sine_pair h.hb h.hc sb sc m.2.1 p.1⟩
    exact ⟨recover_sum d h p s, s⟩
  · rintro ⟨hs, s⟩
    apply (first_iff_second d h).mp
    obtain ⟨k, _, ea, eb, ec⟩ := common_scale d h s
    unfold Data.Sum at hs
    rw [Data.First, ea, eb, ec]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination k * projection hs
    · have e : d.B + d.C + d.A = π := by linarith only [hs]
      linear_combination k * projection e
    · have e : d.C + d.A + d.B = π := by linarith only [hs]
      linear_combination k * projection e

/-- Factorization of the symmetric quadratic defect. This identity allows
arbitrary real coefficients, including zero or negative ones. -/
theorem quad_factor (a b c A B C : ℝ) (hs : A + B + C = π) :
    a ^ 2 + b ^ 2 + c ^ 2 - 2 * (b * c * cos A + c * a * cos B + a * b * cos C) =
      (a - b * cos C - c * cos B) ^ 2 + (b * sin C - c * sin B) ^ 2 := by
  rw [show A = π - (B + C) by linarith only [hs], cos_pi_sub, cos_add]
  linear_combination -b ^ 2 * sin_sq_add_cos_sq C - c ^ 2 * sin_sq_add_cos_sq B

private theorem projection_of_quad {a b c A B C : ℝ} (hs : A + B + C = π)
    (q : a ^ 2 + b ^ 2 + c ^ 2 = 2 * (b * c * cos A + c * a * cos B + a * b * cos C)) :
    a = b * cos C + c * cos B := by
  have e := (quad_factor a b c A B C hs).symm.trans (sub_eq_zero.mpr q)
  linarith only [(sq_add_sq_eq_zero.mp e).1]

/-- A single quadratic equation suffices under the angle-sum constraint. -/
theorem second_iff_quad (d : Data) (h : d.Valid) : d.Second ↔ d.Sum ∧ d.Quad := by
  constructor
  · intro m
    refine ⟨((second_iff_sine d h).mp m).1, ?_⟩
    unfold Data.Quad
    linear_combination -m.1 - m.2.1 - m.2.2
  · rintro ⟨hs, q⟩
    apply (first_iff_second d h).mp
    unfold Data.Sum at hs
    unfold Data.Quad at q
    refine ⟨projection_of_quad hs q, ?_, ?_⟩
    · apply projection_of_quad (A := d.B)
      · linarith only [hs]
      · linear_combination q
    · apply projection_of_quad (A := d.C)
      · linarith only [hs]
      · linear_combination q

/-- Even with equilateral side lengths the sine ratios allow three right angles. -/
theorem sine_without_sum :
    let d : Data := ⟨1, 1, 1, π / 2, π / 2, π / 2⟩
    d.Valid ∧ d.Sine ∧ ¬d.Sum ∧ ¬d.Second := by
  intro d
  have hv : d.Valid := by
    constructor <;> dsimp [d] <;> linarith only [pi_pos]
  have hn : ¬d.Sum := by
    dsimp [Data.Sum, d]
    linarith only [pi_pos]
  exact ⟨hv, ⟨rfl, rfl⟩, hn, fun m => hn ((second_iff_sine d hv).mp m).1⟩

/-- The quadratic equality also allows incorrect angles for equilateral sides. -/
theorem quad_without_sum :
    let d : Data := ⟨1, 1, 1, π / 2, arccos (3 / 4), arccos (3 / 4)⟩
    d.Valid ∧ d.Quad ∧ ¬d.Sum ∧ ¬d.Second := by
  intro d
  have hv : d.Valid := by
    constructor <;> dsimp [d] <;> first
      | exact pi_div_two_pos
      | exact half_lt_self pi_pos
      | norm_num [arccos_pos, arccos_lt_pi]
  have hc : cos (arccos (3 / 4)) = 3 / 4 := cos_arccos (by norm_num) (by norm_num)
  have q : d.Quad := by norm_num [Data.Quad, d, hc, cos_pi_div_two]
  have hn : ¬d.Second := by
    intro m
    have ma := m.1
    norm_num [d, cos_pi_div_two] at ma
  exact ⟨hv, q, fun hs => hn ((second_iff_quad d hv).mpr ⟨hs, q⟩), hn⟩

/-- Without the angle sum, even both scalar conditions together can hold
for side lengths that violate a strict triangle inequality. -/
theorem sine_and_quad_without_sum :
    let d : Data := ⟨3, 1, 1, arccos (-(1 / 6)), arccos (17 / 18), arccos (17 / 18)⟩
    d.Valid ∧ d.Sine ∧ d.Quad ∧ ¬d.Sum ∧ ¬d.Second ∧ d.b + d.c < d.a := by
  intro d
  have hv : d.Valid := by
    constructor <;> norm_num [d, arccos_pos, arccos_lt_pi]
  have ca : cos (arccos (-(1 / 6))) = -(1 / 6) := cos_arccos (by norm_num) (by norm_num)
  have cb : cos (arccos (17 / 18)) = 17 / 18 := cos_arccos (by norm_num) (by norm_num)
  have hs : d.Sine := by
    have sa := sin_pos_of_pos_of_lt_pi hv.hA hv.hAπ
    have sb := sin_pos_of_pos_of_lt_pi hv.hB hv.hBπ
    refine ⟨(div_eq_div_iff sa.ne' sb.ne').mpr ?_, rfl⟩
    apply (sq_eq_sq₀ (mul_pos hv.ha sb).le (mul_pos hv.hb sa).le).mp
    rw [mul_pow, mul_pow, sin_sq, sin_sq]
    norm_num [d, ca, cb]
  have q : d.Quad := by norm_num [Data.Quad, d, ca, cb]
  have hn : ¬d.Second := by
    intro m
    have ma := m.1
    norm_num [d, ca] at ma
  exact ⟨hv, hs, q, fun hsum => hn ((second_iff_sine d hv).mpr ⟨hsum, hs⟩), hn,
    by norm_num [d]⟩

end TriangleData
