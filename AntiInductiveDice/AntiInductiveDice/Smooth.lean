import AntiInductiveDice.Uniform
namespace AntiInductiveDice.Edge
open Filter Topology
noncomputable section
variable {f a b e : Pt → ℝ}

theorem Jet.adjust (h : Jet e f a b) {F : Pt → ℝ} (_he : Rate e)
    (hr : Bound e (fun p => F p - f p)) : Jet e F a b :=
  ⟨h.val,h.der,(hr.add h.rem).eq (Eventually.of_forall fun p => by ring)⟩

theorem Jet.replace (h : Jet e f a b) {F A B : Pt → ℝ}
    (hf : ∀ᶠ p in near, f p = F p) (ha : ∀ p, a p = A p) (hb : ∀ p, b p = B p) :
    Jet e F A B := by
  rw [← funext ha,← funext hb]
  exact ⟨h.val,h.der,h.rem.eq (by filter_upwards [hf] with p hp; rw [hp])⟩

theorem tJet (he : Rate e) : Jet e T (fun _ => 0) (fun _ => 1) :=
  ⟨constG 0,constG 1,he.zero.eq (by simp)⟩

private theorem trigGen (hf : Jet e f a b) (he : Rate e)
    (F : ℝ → ℝ) (c : ℝ) (hc : ∀ y, |F y - (1 - c*y^2)| ≤ y^4) :
    Jet e (fun p => F (p.t*f p)) (fun _ => 1) (fun p => -c*a p^2) := by
  have h := ((constG 1).jet he).sub ((((constG c).jet he).mul (tJet he) he).mul (hf.mul hf he) he)
  have hh : Jet e (fun p => 1-c*(p.t*f p)^2) (fun _ => 1) (fun p => -c*a p^2) :=
    h.replace (Eventually.of_forall fun p => by unfold T; ring)
      (fun p => by ring) (fun p => by ring)
  refine hh.adjust he ?_
  refine (he.four.times ((hf.grow he).power 4)).mono ?_
  refine Eventually.of_forall fun p => (hc _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ T p ^ 2 * f p ^ 4)]
  unfold T
  exact le_of_eq (by ring)

theorem Jet.cos (hf : Jet e f a b) (he : Rate e) :
    Jet e (fun p => Real.cos (p.t*f p)) (fun _ => 1) (fun p => -(1/2)*a p^2) := by
  apply trigGen hf he
  intro y
  exact abs_le.mpr ⟨by linarith [Real.one_sub_sq_div_two_le_cos (x := y),pow_nonneg (sq_nonneg y) 2],
    by nlinarith [Real.cos_le_one_sub_sq_div_two_add_pow_four y, sq_nonneg (y^2)]⟩

private theorem sinc_err (y : ℝ) : |Real.sinc y - (1-1/6*y^2)| ≤ y^4 := by
  suffices h : ∀ z : ℝ, 0 ≤ z → |Real.sinc z - (1-1/6*z^2)| ≤ z^4 by
    rcases le_total 0 y with hy | hy
    · exact h _ hy
    · simpa [show (-y)^4=y^4 by ring] using h (-y) (by linarith)
  intro z hz
  rcases hz.eq_or_lt with hz|hz
  · subst z; norm_num
  rw [Real.sinc_of_ne_zero hz.ne', abs_le, le_sub_iff_add_le, sub_le_iff_le_add,
    le_div_iff₀ hz,div_le_iff₀ hz]
  constructor <;> nlinarith [Real.sin_ge_sub_cube hz.le,
    Real.sin_le_sub_cube_add_pow_five hz.le,pow_nonneg hz.le 5]

theorem Jet.sinc (hf : Jet e f a b) (he : Rate e) :
    Jet e (fun p => Real.sinc (p.t*f p)) (fun _ => 1) (fun p => -(1/6)*a p^2) :=
  trigGen hf he _ _ sinc_err

private theorem exp_quad {r s : ℝ} (hr : r ≤ 0) (hs : s ≤ 0) :
    |Real.exp r - (Real.exp s + Real.exp s*(r-s))| ≤ (r-s)^2 := by
  have h (a b : ℝ) : Real.exp b*(a-b+1) ≤ Real.exp a := by
    have h' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-b)) (Real.exp_pos b).le
    rwa [← Real.exp_add,add_sub_cancel] at h'
  have hab : (Real.exp r-Real.exp s)*(r-s) ≤ (r-s)^2 := by
    rcases le_total s r with h'|h'
    · have he := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hr) (sub_nonneg.mpr h')
      have h1 : Real.exp r-Real.exp s ≤ r-s := by nlinarith [h s r]
      nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h')]
    · have he := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hs) (sub_nonneg.mpr h')
      have h1 : Real.exp s-Real.exp r ≤ s-r := by nlinarith [h r s]
      nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h')]
  exact abs_le.mpr ⟨by nlinarith [h r s,sq_nonneg (r-s)],by nlinarith [h s r]⟩

theorem Jet.exp (hf : Jet e f a b) (he : Rate e)
    (h₁ : ∀ᶠ p in near, f p ≤ 0) (h₂ : ∀ p, a p ≤ 0) :
    Jet e (fun p => Real.exp (f p)) (fun p => Real.exp (a p))
      (fun p => Real.exp (a p)*b p) := by
  have h0 : G (fun p => Real.exp (a p)) := Bound.of_le <| Eventually.of_forall fun p => by
    rw [Real.abs_exp]; exact Real.exp_le_one_iff.mpr (h₂ p)
  have hd : Jet e (fun p => f p-a p) (fun _ => 0) b :=
    (hf.sub (hf.val.jet he)).replace (by simp) (by simp) (by simp)
  have hq : Bound e (fun p => (f p-a p)^2) :=
    (hd.mul hd he).rem.eq (Eventually.of_forall fun p => by ring)
  have h : Jet e (fun p => Real.exp (a p) + Real.exp (a p)*(f p-a p))
      (fun p => Real.exp (a p)) (fun p => Real.exp (a p)*b p) :=
    ((h0.jet he).add ((h0.jet he).mul hd he)).replace (by simp) (by simp) (by simp)
  refine h.adjust he (hq.mono ?_)
  filter_upwards [h₁] with p hp
  exact (exp_quad hp (h₂ p)).trans (le_abs_self _)

theorem weight_jet (he : Rate e) :
    Jet e (fun p => p.t*weight p.t) (fun _ => 2) (fun _ => -1/6) := by
  have hc := ((constG (1/2)).jet he).cos he
  have hs := ((constG (1/2)).jet he).sinc he
  have h : Jet e (fun p => 2-T p/6) (fun _ => 2) (fun _ => -1/6) :=
    ⟨constG _,constG _,he.zero.eq (Eventually.of_forall fun p => by ring)⟩
  refine h.adjust he ?_
  have hb := (((constG 2).jet he).mul hc he).sub (h.mul hs he)
  refine (hb.rem.times (constG 2)).mono ?_
  filter_upwards [smallT] with p hp
  have hπ : p.t < Real.pi := by linarith [hp.2,Real.pi_gt_three]
  let z := p.t*(1/2)
  have hz : 0 < z := by unfold z; linarith [hp.1]
  have hl : 1/2 ≤ Real.sinc z := by
    have h' : z ≤ 1/2 := by unfold z; linarith [hp.2]
    have h'' : |z| < Real.pi/2 := by rw [abs_of_pos hz]; linarith [Real.pi_gt_three]
    exact le_trans (by nlinarith [Real.one_sub_sq_div_two_le_cos (x := z)]) (Real.cos_le_sinc h'')
  have hwz : p.t*weight p.t * Real.sinc z = 2*Real.cos z := by
    have hn : Real.sin z ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hz (by unfold z; linarith)).ne'
    rw [weight_eq _ hp.1 hπ,show p.t/2 = z by unfold z; ring,Real.sinc_of_ne_zero hz.ne']
    field_simp
    unfold z
    ring
  let r := p.t*weight p.t-(2-T p/6)
  have eq : (2*Real.cos z-(2-T p/6)*Real.sinc z) = r*Real.sinc z := by
    unfold r
    rw [← hwz]; ring
  have hmul : |r| ≤ |r*Real.sinc z*2| := by
    rw [abs_mul,abs_mul,abs_of_pos (by linarith : 0 < Real.sinc z),abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [mul_le_mul_of_nonneg_left hl (abs_nonneg r)]
  refine hmul.trans_eq ?_
  rw [← eq]
  congr 1
  unfold z
  ring

end
end AntiInductiveDice.Edge
