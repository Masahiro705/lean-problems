import Jyoya.ThreeCore

/-! Existence, uniqueness and transversality of the two secants and their chord. -/

noncomputable section
namespace Jyoya.Problem3

/-- A secant through A and (0,s) has parameter 1 at A. The other root
u, when negative, gives a distinct point and exhausts the possibilities. -/
private theorem other_iff {b c t h d s u : ℝ}
    (ht : t < 0) (ha : onCircle b c d (t,h))
    (hu : u * (t^2 + (h-s)^2) = s^2 + d*s - b*c) (hun : u < 0) (P : Point) :
    (onCircle b c d P ∧ onLine (0,s) (t,h) P ∧ P ≠ (t,h)) ↔
      P = (u*t, s + u*(h-s)) := by
  change t^2 + h^2 + (b-c)*t + d*h = b*c at ha
  have hparam (a : ℝ) :
      ((0,s) : Point) + a • (((t,h) : Point) - (0,s)) = (a*t, s + a*(h-s)) := by
    ext <;> simp
  constructor
  · rintro ⟨hp, ⟨a, ha'⟩, hn⟩
    rw [hparam] at ha'
    subst P
    have h1 : a ≠ 1 := by
      rintro rfl
      apply hn
      ext <;> simp
    have ht2 := sq_pos_of_ne_zero ht.ne
    have h2 : t^2 + (h-s)^2 ≠ 0 := by positivity
    have haeq : a = u := by
      change (a*t)^2 + (s + a*(h-s))^2 + (b-c)*(a*t) + d*(s + a*(h-s)) = b*c at hp
      apply mul_right_cancel₀ h2
      apply mul_left_cancel₀ (sub_ne_zero.mpr h1)
      linear_combination hp - a*ha - (a-1)*hu
    rw [haeq]
  · rintro rfl
    refine ⟨?_, ⟨u, (hparam _).symm⟩, ?_⟩
    · change (u*t)^2 + (s + u*(h-s))^2 + (b-c)*(u*t) + d*(s + u*(h-s)) = b*c
      linear_combination u*ha + (u-1)*hu
    · intro he
      have ht' : u*t = t := congrArg Prod.fst he
      exact ht.not_ge (ht' ▸ (mul_pos_of_neg_of_neg hun ht).le)

/-- The positive vertical difference gives a non-horizontal line MX.
The negative signed determinant locates its intercept left of the origin. -/
private theorem intercept {X M : Point} (hd : 0 < X.2 - M.2)
    (hs : M.1*X.2 - X.1*M.2 < 0) :
    X ≠ M ∧ (∃! y : ℝ, onLine M X (y,0)) ∧ ∀ y : ℝ, onLine M X (y,0) → y < 0 := by
  let v := -M.2 / (X.2 - M.2)
  have hv : v * (X.2 - M.2) = -M.2 := div_mul_cancel₀ _ hd.ne'
  let y := M.1 + v * (X.1 - M.1)
  have hy : onLine M X (y,0) := by
    refine ⟨v, ?_⟩
    ext
    · rfl
    · change (0 : ℝ) = M.2 + v * (X.2 - M.2)
      rw [hv, add_neg_cancel]
  have uniq (z : ℝ) (hz : onLine M X (z,0)) : z = y := by
    obtain ⟨a, ha⟩ := hz
    have h0 : (0 : ℝ) = M.2 + a * (X.2 - M.2) := congrArg Prod.snd ha
    have he : a = v := by
      apply mul_right_cancel₀ hd.ne'
      linarith only [h0,hv]
    rw [he] at ha
    exact congrArg Prod.fst ha
  refine ⟨fun he => ?_, ⟨y, hy, uniq⟩, fun z hz => ?_⟩
  · rw [he, sub_self] at hd
    exact lt_irrefl _ hd
  · rw [uniq z hz]
    apply (mul_lt_mul_iff_of_pos_right hd).mp
    rw [zero_mul]
    have h : y * (X.2 - M.2) = M.1*X.2 - X.1*M.2 := by
      unfold y
      linear_combination (X.1 - M.1)*hv
    exact h.trans_lt hs

/-- The height exceeds the diameter. A is strictly to the left of D. -/
theorem coordinate_strict {b c t h r : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : h ≠ 0) (hr : 0 < r)
    (hlt : length ((t,h) - (-b,0) : Point) < length ((t,h) - (c,0) : Point))
    (hB : b*(t+b)+r*h = b*length ((t,h) - (-b,0) : Point))
    (hC : c*(c-t)+r*h = c*length ((t,h) - (c,0) : Point)) :
    2*r < h ∧ t < 0 := by
  obtain ⟨_, h₂, ht, _, _⟩ := coordinate_data hb hc hh hr hlt hB hC
  exact ⟨h₂, ht⟩

/-- No secants or intersection points are assumed. All claims are derived
from the pre-intersection hypotheses of `coordinate_solution`. -/
theorem coordinate_construction {b c t h r d : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : h ≠ 0) (hr : 0 < r)
    (hlt : length ((t,h) - (-b,0) : Point) < length ((t,h) - (c,0) : Point))
    (hB : b*(t+b)+r*h = b*length ((t,h) - (-b,0) : Point))
    (hC : c*(c-t)+r*h = c*length ((t,h) - (c,0) : Point))
    (ha : onCircle b c d (t,h)) :
    (∃! X : Point, onCircle b c d X ∧ onLine (0,0) (t,h) X ∧ X ≠ (t,h)) ∧
    (∃! M : Point, onCircle b c d M ∧ onLine (0,r) (t,h) M ∧ M ≠ (t,h)) ∧
    ∀ X M : Point, (onCircle b c d X ∧ onLine (0,0) (t,h) X ∧ X ≠ (t,h)) →
      (onCircle b c d M ∧ onLine (0,r) (t,h) M ∧ M ≠ (t,h)) →
      X ≠ M ∧ (∃! y : ℝ, onLine M X (y,0)) ∧ ∀ y : ℝ, onLine M X (y,0) → y < 0 := by
  obtain ⟨hh',hr',ht,he,hf⟩ := coordinate_data hb hc hh hr hlt hB hC
  have hgap := sub_pos.mpr hr'
  have ht2 := sq_pos_of_ne_zero ht.ne
  let α := -(b*c)/(t^2+h^2)
  let β := -r/(h-2*r)
  have hα : α*(t^2+h^2) = -(b*c) := div_mul_cancel₀ _ (by positivity)
  have hβ : (h-2*r)*β = -r := mul_div_cancel₀ _ hgap.ne'
  have hαn : α < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hb hc)) (by positivity)
  have hβn : β < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hr) hgap
  have hβ' : β*(t^2+(h-r)^2) = r^2 + d*r - b*c := by
    change t^2 + h^2 + (b-c)*t + d*h = b*c at ha
    apply mul_left_cancel₀ (mul_pos hh' hgap).ne'
    linear_combination h*(t^2+(h-r)^2)*hβ - r*(h-2*r)*ha + r*t*he + (h-r)*hf
  have hx := other_iff (s := 0) ht ha (by simpa using hα : α * (t^2 + (h-0)^2) =
    0^2 + d*0 - b*c) hαn
  have hm := other_iff ht ha hβ' hβn
  refine ⟨⟨_, (hx _).mpr rfl, fun X => (hx X).mp⟩,
    ⟨_, (hm _).mpr rfl, fun M => (hm M).mp⟩, ?_⟩
  intro X M hX hM
  rw [(hx X).mp hX, (hm M).mp hM]
  simp only [sub_zero, zero_add]
  apply intercept
  · change 0 < α*h - (r + β*(h-r))
    apply (mul_pos_iff_of_pos_left (mul_pos hh' hgap)).mp
    have e : h*(h-2*r)*(α*h - (r + β*(h-r))) = -α*(h-2*r)*t^2 := by
      linear_combination (h-2*r)*hα - hf - h*(h-r)*hβ
    rw [e]
    exact mul_pos (mul_pos (neg_pos.mpr hαn) hgap) ht2
  · change β*t*(α*h) - α*t*(r + β*(h-r)) < 0
    rw [show β*t*(α*h) - α*t*(r + β*(h-r)) = α*t*r*(β-1) by ring]
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos_of_neg_of_neg hαn ht) hr) (by linarith)

/-- Both chord endpoints lying strictly below the axis forces the
intercept to be outside the base segment. Use the sign of the power of
the intercept relative to the circumcircle. -/
private theorem outside_base {b c d y : ℝ} {X M : Point}
    (hc : 0 < c) (hx : onCircle b c d X) (hm : onCircle b c d M)
    (hX : X.2 < 0) (hM : M.2 < 0) (hne : X ≠ M)
    (hy : y < 0) (hY : onLine M X (y,0)) : y < -b := by
  obtain ⟨v, hv⟩ := hY
  have h1 : y = M.1 + v * (X.1 - M.1) := congrArg Prod.fst hv
  have h0 : (0 : ℝ) = M.2 + v * (X.2 - M.2) := congrArg Prod.snd hv
  have hv0 : v ≠ 0 := by
    intro he
    rw [he, zero_mul, add_zero] at h0
    exact hM.ne h0.symm
  have hvpos : 0 < v*(v-1) := by
    apply (mul_pos_iff_of_pos_right (mul_pos_of_neg_of_neg hX hM)).mp
    rw [show v*(v-1)*(X.2*M.2) = (v*X.2)^2 by linear_combination (v*X.2)*h0]
    exact sq_pos_of_ne_zero (mul_ne_zero hv0 hX.ne)
  have hsq : 0 < (X.1-M.1)^2 + (X.2-M.2)^2 := by
    by_cases hx1 : X.1 = M.1
    · have hx2 : X.2 ≠ M.2 := fun he => hne (Prod.ext hx1 he)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx2))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hx1)) (sq_nonneg _)
  have hp : (y+b)*(y-c) = v*(v-1)*((X.1-M.1)^2 + (X.2-M.2)^2) := by
    rw [h1]
    unfold onCircle at hx hm
    linear_combination v*hx + (1-v)*hm + (M.2 + v*(X.2-M.2) + d)*h0
  have hp' : 0 < (y+b)*(y-c) := hp.symm ▸ mul_pos hvpos hsq
  by_contra! hn
  exact hp'.not_ge (mul_nonpos_of_nonneg_of_nonpos (by linarith only [hn])
    (by linarith only [hy,hc]))

/-- The problem uses the line BC. In fact its intersection with MX is
strictly beyond B, so requiring it to lie on the segment would be impossible. -/
theorem coordinate_extension {b c t h r d y : ℝ} {X M : Point}
    (hb : 0 < b) (hc : 0 < c) (hh : h ≠ 0) (hr : 0 < r)
    (hlt : length ((t,h) - (-b,0) : Point) < length ((t,h) - (c,0) : Point))
    (hB : b*(t+b)+r*h = b*length ((t,h) - (-b,0) : Point))
    (hC : c*(c-t)+r*h = c*length ((t,h) - (c,0) : Point))
    (ha : onCircle b c d (t,h))
    (hx : onCircle b c d X) (hx' : onLine (0,0) (t,h) X) (hx0 : X ≠ (t,h))
    (hm : onCircle b c d M) (hm' : onLine (0,r) (t,h) M) (hm0 : M ≠ (t,h))
    (hY : onLine M X (y,0)) : y < -b := by
  obtain ⟨hne, _, hy⟩ := (coordinate_construction hb hc hh hr hlt hB hC ha).2.2 X M
    ⟨hx,hx',hx0⟩ ⟨hm,hm',hm0⟩
  obtain ⟨hh',hr',ht,he,hf⟩ := coordinate_data hb hc hh hr hlt hB hC
  have hgap := sub_pos.mpr hr'
  have ht2 := sq_pos_of_ne_zero ht.ne
  refine outside_base hc hx hm ?_ ?_ hne (hy y hY) hY
  · let α := -(b*c)/(t^2+h^2)
    have hα : α*(t^2+h^2) = -(b*c) := div_mul_cancel₀ _ (by positivity)
    have hαn : α < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hb hc)) (by positivity)
    have e := other_iff (s := 0) ht ha (by simpa using hα : α * (t^2 + (h-0)^2) =
      0^2 + d*0 - b*c) hαn X
    rw [e.mp ⟨hx, hx', hx0⟩]
    simpa using mul_neg_of_neg_of_pos hαn hh'
  · let β := -r/(h-2*r)
    have hβ : (h-2*r)*β = -r := mul_div_cancel₀ _ hgap.ne'
    have hβn : β < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hr) hgap
    have hβ' : β*(t^2+(h-r)^2) = r^2 + d*r - b*c := by
      change t^2 + h^2 + (b-c)*t + d*h = b*c at ha
      apply mul_left_cancel₀ (mul_pos hh' hgap).ne'
      linear_combination h*(t^2+(h-r)^2)*hβ - r*(h-2*r)*ha + r*t*he + (h-r)*hf
    rw [(other_iff ht ha hβ' hβn M).mp ⟨hm, hm', hm0⟩]
    change r+β*(h-r) < 0
    apply (mul_lt_mul_iff_of_pos_left hgap).mp
    rw [mul_zero, show (h-2*r)*(r+β*(h-r)) = -r^2 by linear_combination (h-r)*hβ]
    exact neg_neg_of_pos (by positivity)

end Jyoya.Problem3

