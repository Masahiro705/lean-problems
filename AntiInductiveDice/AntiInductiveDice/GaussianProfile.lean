import AntiInductiveDice.Profile
namespace AntiInductiveDice.Edge
open MeasureTheory Filter Topology Set
noncomputable section

def lead (c : Coeff) (u : ℝ) :=
  (saw u + 2*c.a/(-2*c.r)) / Real.sqrt (2*Real.pi*(-2*c.r))

def nextTerm (c : Coeff) (u : ℝ) :=
  let v := -2*c.r
  (q u/v + 3*ltwo c u/v^2 + 15*lthree c u/v^3 - 35*c.a^3/v^4) /
    Real.sqrt (2*Real.pi*v)

def approxGap (c : Coeff) (n : ℕ) (u : ℝ) := lead c u + nextTerm c u/n

theorem gaussInt {r : ℝ} (hr : r < 0) (m k : ℕ) :
    IntegrableOn (fun x : ℝ => (2+x^2)^m*(x^2)^k*Real.exp (r*x^2)) (Ioi 0) := by
  induction m generalizing k with
  | zero =>
    have h := integrableOn_rpow_mul_exp_neg_mul_sq (neg_pos.mpr hr)
      (s := ((2*k:ℕ):ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) (2*k)])
    simpa only [pow_zero,one_mul,Real.rpow_natCast,neg_neg,pow_mul] using h
  | succ m ih =>
    refine IntegrableOn.congr_fun (((ih k).const_mul (2:ℝ)).add (ih (k+1))) ?_ measurableSet_Ioi
    intro x _
    simp only [Pi.add_apply,pow_succ]
    ring

variable {c : Coeff}
private def term (r : ℝ) (j : ℕ) (a x : ℝ) := a*(x^j*Real.exp (r*x^2))
private theorem tint (hc : c.r < 0) (j : ℕ) (a : ℝ) :
    IntegrableOn (term c.r j a) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (neg_pos.mpr hc)
    (s := (j:ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  unfold term
  simpa only [IntegrableOn, Real.rpow_natCast,neg_neg] using h.const_mul a

private theorem splitP (c : Coeff) (n : ℕ) (u x : ℝ) :
    profile c n u x =
      term c.r 0 (saw u) x +
      term c.r 2 (2*c.a+q u/n) x +
      term c.r 4 (ltwo c u/n) x +
      term c.r 6 (lthree c u/n) x -
      term c.r 8 (c.a^3/3/n) x := by
  unfold profile P0 P1 term
  ring

theorem profile_int (hc : c.r < 0) (n : ℕ) (u : ℝ) :
    IntegrableOn (profile c n u) (Ioi 0) := by
  simp_rw [show profile c n u = _ from funext (splitP c n u)]
  exact ((((tint hc _ _).add (tint hc _ _)).add (tint hc _ _)).add
    (tint hc _ _)).sub (tint hc _ _)

private theorem constants {r : ℝ} (hr : r < 0) :
    Real.sqrt (Real.pi / (-r))/2 = Real.pi/Real.sqrt (2*Real.pi*(-2*r)) ∧
    Real.sqrt Real.pi / (2*Real.sqrt (-r)) = Real.pi/Real.sqrt (2*Real.pi*(-2*r)) := by
  rw [show 2*Real.pi*(-2*r) = 2^2*Real.pi*(-r) by ring,Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity),Real.sqrt_sq (by norm_num),
    Real.sqrt_div Real.pi_pos.le]
  have hp := Real.pi_pos
  have hn := neg_pos.mpr hr
  constructor <;> field_simp <;> nlinarith [Real.sq_sqrt hp.le]

set_option maxHeartbeats 1000000 in
theorem profile_integral (hc : c.r < 0) (n : ℕ) (u : ℝ) :
    (∫ x in Ioi (0:ℝ), profile c n u x) = Real.pi * approxGap c n u := by
  have addT (f g : ℝ → ℝ) (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) :
      IntegrableOn (fun x => f x + g x) (Ioi 0) := hf.add hg
  have hr := neg_pos.mpr hc
  simp_rw [splitP]
  rw [integral_sub, integral_add, integral_add, integral_add]
  · simp only [term,integral_const_mul,pow_zero,one_mul]
    have h0 := integral_gaussian_Ioi (-c.r)
    have h2 := gauss2 _ hr
    have h4 := integral4 _ hr
    have h6 := integral6 _ hr
    have h8 := integral8 _ hr
    simp only [neg_neg] at h0 h2 h4 h6 h8
    rw [h0,h2,h4,h6,h8,(constants hc).1]
    have hπ : Real.sqrt Real.pi = Real.pi/Real.sqrt (2*Real.pi*(-2*c.r)) *
        (2*Real.sqrt (-c.r)) := (div_eq_iff (by positivity)).mp (constants hc).2
    rw [hπ]
    unfold approxGap lead nextTerm
    by_cases hn : n = 0
    · subst n
      simp only [Nat.cast_zero,div_zero,add_zero,zero_mul,sub_zero]
      field_simp [hc.ne]
      ring
    field_simp [hc.ne]
    ring
  all_goals repeat' first | exact tint hc _ _ | apply addT

end
end AntiInductiveDice.Edge
