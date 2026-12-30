module
public import FLT.Height.Parameters

/-! Optimality within Gauge with q = 2 and fixed upper expense 2.112.
This comparison is logically independent of the proof of FLT. -/
noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic.Fiber
open Real Shape
private lemma upperSlope (s : Gauge) {a : ℝ} (ha : 0 ≤ a)
    (hsq : 2 * (s.d * (2 - s.d)) ≤ a^2) :
    s.slope ≤ (1 + 0.840897)*a - 2 := by
  have he : exp (-(log 2/2)/2) ≤ 0.840897 := by
    apply (pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num) (by decide : 4 ≠ 0)).mp
    rw [← exp_natCast_mul, show ((4:ℕ):ℝ) * (-(log 2/2)/2) = -log 2 by push_cast; ring,
        exp_neg, exp_log (by norm_num)]
    norm_num
  have h := sqrt_le_iff.mpr ⟨ha, hsq⟩
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at h
  have hh := mul_le_mul he h (by positivity) (by norm_num)
  have hg := s.gain
  simp only [unitGain, score, weightLog, q, ite_true, Bool.false_eq_true, ite_false,
    neg_zero, zero_div, exp_zero, one_mul, mul_one] at hg
  linarith only [h, hh, hg]

private lemma belowCutoff (s : Gauge) (N : ℕ)
    (h : (s.slope - 1/2) * N + 1/2 - s.loss ≤ 3.04) : N < s.bits := by
  by_contra! he
  have h' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he : (s.bits:ℝ) ≤ N)
    (sub_nonneg.mpr s.grow)
  have hb : (s.slope - 1/2) * s.bits + 1/2 - s.loss ≤ 3.04 := by linarith
  linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ log 2 by positivity),
    log_two_lt_d9, s.cutoff]

private lemma sevenSlope (s : Gauge) (hk : s.k = 7) :
    s.slope ≤ 0.57673 ∧ 7/2 ≤ s.reserve := by
  have hd := s.enough
  rw [hk] at hd
  norm_num at hd
  have d : s.d ≤ 6/7 := by linarith only [hd]
  have h := upperSlope s (a := 1.39971) (by norm_num) (by
    nlinarith only [d, sq_nonneg (s.d - 6/7)])
  exact ⟨by linarith only [h], by
    linarith only [s.dlow, mul_le_mul_of_nonneg_left d (show 0 ≤ s.reserve by linarith [s.rlo])]⟩

/-- Exact minima of the three integer cutoff exponents for the specified tests. -/
public theorem optimal_bits :
    IsLeast {b : ℕ | ∃ s : Gauge, s.k = 5 ∧ s.loss = 1 ∧ s.bits = b} 70 ∧
    IsLeast {b : ℕ | ∃ s : Gauge, s.k = 7 ∧ s.loss = 1 ∧ s.bits = b} 47 ∧
    IsLeast {b : ℕ | ∃ s : Gauge, s.k = 7 ∧ s.bits = b} 40 := by
  refine ⟨⟨⟨five,rfl,rfl,rfl⟩, ?_⟩, ⟨⟨seven,rfl,rfl,rfl⟩, ?_⟩, ⟨⟨sharpEven,rfl,rfl⟩, ?_⟩⟩
  · rintro _ ⟨s,hk,hl,rfl⟩
    have hd := s.enough
    rw [hk] at hd
    norm_num at hd
    have h := upperSlope s (a := 1.385641) (by norm_num) (by
      nlinarith only [hd, sq_nonneg (s.d - 4/5)])
    exact belowCutoff s 69 (by norm_num; linarith only [h,hl])
  · rintro _ ⟨s,hk,hl,rfl⟩
    exact belowCutoff s 46 (by norm_num; linarith only [(sevenSlope s hk).1,hl])
  · rintro _ ⟨s,hk,rfl⟩
    obtain ⟨hu,hr⟩ := sevenSlope s hk
    have h := mul_le_mul_of_nonneg_left hr (show 0 ≤ s.slope by linarith [s.grow])
    exact belowCutoff s 39 (by norm_num; linarith only [hu,h,s.cap])
end OAI.NumberTheory.Beal.Cyclic.Fiber
end
