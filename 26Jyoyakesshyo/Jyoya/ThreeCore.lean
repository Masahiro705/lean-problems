import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# 3. Incenter and projection

Use orthonormal coordinates with D the origin, BC the horizontal axis pointing
toward C, and A above BC. Write B = (-b,0), C = (c,0), A = (t,h), I = (0,r).
We use the bisectors at B and C to locate the incenter.
-/

noncomputable section
namespace Jyoya.Problem3

abbrev Point := ℝ × ℝ

def dot (u v : Point) := u.1 * v.1 + u.2 * v.2

def det (u v : Point) := u.1 * v.2 - u.2 * v.1

def length (v : Point) := Real.sqrt (dot v v)

/-- The ordinary, unsigned angle PQS in radians. -/
def angle (P Q S : Point) :=
  Real.arccos (dot (P - Q) (S - Q) / (length (P - Q) * length (S - Q)))

def onLine (P Q T : Point) : Prop := ∃ k : ℝ, T = P + k • (Q - P)

/-- Every circle through B and C has this equation for some d. -/
def onCircle (b c d : ℝ) (V : Point) : Prop :=
  V.1 ^ 2 + V.2 ^ 2 + (b - c) * V.1 + d * V.2 = b*c

/-- Cosines of the bisected angles at B and C yield the two scalar
projection identities hB,hC. Eliminate the two side lengths. -/
private theorem incenter_data {b c t h r p q : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : h ≠ 0) (hr : 0 < r)
    (hp : 0 ≤ p) (hlt : p < q)
    (hp2 : p^2 = (t+b)^2 + h^2) (hq2 : q^2 = (t-c)^2 + h^2)
    (hB : b*(t+b)+r*h = b*p) (hC : c*(c-t)+r*h = c*q) :
    0 < h ∧ 2*r < h ∧ t < 0 ∧
    (h-2*r)*(b-c) = 2*r*t ∧ (h-2*r)*(b*c) = h*r^2 := by
  have ha : 0 < b+c := by positivity
  have hh' : 0 < h := by
    apply (mul_pos_iff_of_pos_left hr).mp
    have h₁ : t+b < p := by nlinarith only [hp2, hp, sq_pos_of_ne_zero hh]
    linarith only [hB, mul_lt_mul_of_pos_left h₁ hb]
  have h₁ : b^2*(h-2*r) - 2*b*r*t = h*r^2 := by
    apply mul_left_cancel₀ hh
    linear_combination -(b*p+b*(t+b)+r*h)*hB - b^2*hp2
  have h₂ : c^2*(h-2*r) + 2*c*r*t = h*r^2 := by
    apply mul_left_cancel₀ hh
    linear_combination -(c*q+c*(c-t)+r*h)*hC - c^2*hq2
  have he : (h-2*r)*(b-c) = 2*r*t := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination h₁ - h₂
  have hf : (h-2*r)*(b*c) = h*r^2 := by linear_combination h₁ - b*he
  have hr' : 0 < h-2*r := by
    apply (mul_pos_iff_of_pos_right (mul_pos hb hc)).mp
    rw [hf]
    positivity
  refine ⟨hh', sub_pos.mp hr', ?_, he, hf⟩
  have hf' : (h-2*r)*(q^2-p^2) = -(2*(b+c)*(h-r))*t := by
    linear_combination (h-2*r)*(hq2-hp2) - (b+c)*he
  have hpos : 0 < q^2-p^2 := by nlinarith only [hp, hlt]
  have hneg : -(2*(b+c)*(h-r)) < 0 := by
    have : 0 < h-r := by linarith only [hr, hr']
    exact neg_neg_of_pos (by positivity)
  by_contra! hn
  exact (mul_nonpos_of_nonpos_of_nonneg hneg.le hn).not_gt (hf' ▸ mul_pos hr' hpos)

/-- Remove the known root A in the two line-circle intersections.
The resulting equation for Y uses neither intersection parameter. -/
private theorem secants {b c t h r d α β y : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (ht : t < 0)
    (he : (h-2*r)*(b-c) = 2*r*t) (hf : (h-2*r)*(b*c) = h*r^2)
    (ha : t^2 + h^2 + (b-c)*t + d*h = b*c)
    (hx : (α*t)^2 + (α*h)^2 + (b-c)*(α*t) + d*(α*h) = b*c)
    (hm : (β*t)^2 + (r+β*(h-r))^2 + (b-c)*(β*t) + d*(r+β*(h-r)) = b*c)
    (hα : α ≠ 1) (hβ : β ≠ 1)
    (hy : y*(α*h-(r+β*(h-r))) = α*r*t*(β-1)) :
    (h-2*r)*t*y = h*r*(h-r) := by
  have hx' : α*(t^2+h^2) = -(b*c) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hα)
    linear_combination hx - α*ha
  have hm' : β*(t^2+(h-r)^2) = r^2+d*r-b*c := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hβ)
    linear_combination hm - β*ha
  have hparam : (h-2*r)*β = -r := by
    have ht2 := sq_pos_of_ne_zero ht.ne
    apply mul_left_cancel₀ (show h*(t^2+(h-r)^2) ≠ 0 by positivity)
    linear_combination h*(h-2*r)*hm' + r*(h-2*r)*ha - r*t*he - (h-r)*hf
  have hxy : y*(α*h*(h-2*r)+r^2) = -α*r*t*(h-r) := by
    linear_combination (h-2*r)*hy + (y*(h-r)+α*r*t)*hparam
  have hcirc : h*(α*h*(h-2*r)+r^2) = -α*(h-2*r)*t^2 := by
    linear_combination (h-2*r)*hx' - hf
  have hα' : α ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hx'
    exact (neg_neg_of_pos (mul_pos hb hc)).ne hx'.symm
  apply mul_left_cancel₀ (mul_ne_zero hα' ht.ne)
  linear_combination y*hcirc - h*hxy

private theorem angle_scaled (u v w z : Point) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hd : a*dot u v = b*dot w z) (he : a*det u v = -b*det w z) :
    dot u v / (length u * length v) = dot w z / (length w * length z) := by
  have hlen (s : ℝ) (hs : 0 < s) (P Q : Point) :
      s*(length P * length Q) = Real.sqrt ((s*dot P Q)^2+(s*det P Q)^2) := by
    have hsq : (s*dot P Q)^2+(s*det P Q)^2 = s^2 * (dot P P * dot Q Q) := by
      unfold dot det
      ring
    have hn : 0 ≤ dot P P := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    unfold length
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul hn, Real.sqrt_sq hs.le]
  have hnorm : a*(length u * length v) = b*(length w * length z) := by
    rw [hlen a ha, hlen b hb, hd, he, neg_mul, neg_sq]
  rw [← mul_div_mul_left _ _ ha.ne', hd, hnorm, mul_div_mul_left _ _ hb.ne']

/-- Compare normalized dot products, so the supplement cannot be mistaken
for the requested angle even when H lies below BC. -/
private theorem projection {t h r y x z : ℝ}
    (hr : 0 < r) (hr' : 2*r < h) (ht : t < 0)
    (hY : (h-2*r)*t*y = h*r*(h-r))
    (hline : r*x+y*z = r*y) (hperp : (t-x)*y = (h-z)*r) :
    angle (t,h) (x,z) (0,0) = angle (t,h) (0,r) (0,0) := by
  have hh : 0 < h := by linarith only [hr, hr']
  have hh' : 0 < h-r := by linarith only [hr, hr']
  have hy : y < 0 := by
    by_contra! hy
    have hle := mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_pos_of_neg (sub_pos.mpr hr') ht).le hy
    rw [hY] at hle
    exact hle.not_gt (by positivity)
  have hy' := neg_pos.mpr hy
  have ht' := neg_pos.mpr ht
  have hk : 0 < x-t := by
    apply (mul_pos_iff_of_pos_right (show 0 < r^2+y^2 by positivity)).mp
    calc
      0 < r*((-t)*r+(h-r)*(-y)) := by positivity
      _ = (x-t)*(r^2+y^2) := by linear_combination -r*hline + y*hperp
  apply congrArg Real.arccos
  apply angle_scaled _ _ _ _ ((h-r)*r) ((x-t)*(-y)) (by positivity) (by positivity)
  · simp only [dot, Prod.fst_sub, Prod.snd_sub]
    linear_combination (h-r)*((x-t)*hline + z*hperp)
  · simp only [det, Prod.fst_sub, Prod.snd_sub]
    linear_combination -(x-t)*hY - t*(h-r)*hperp

theorem length_sq (u : Point) : length u ^ 2 = u.1 ^ 2 + u.2 ^ 2 := by
  unfold length dot
  rw [Real.sq_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]
  ring

/-- Common metric consequences of the two bisectors and the strict side inequality. -/
theorem coordinate_data {b c t h r : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : h ≠ 0) (hr : 0 < r)
    (hlt : length ((t,h) - (-b,0) : Point) < length ((t,h) - (c,0) : Point))
    (hB : b*(t+b)+r*h = b*length ((t,h) - (-b,0) : Point))
    (hC : c*(c-t)+r*h = c*length ((t,h) - (c,0) : Point)) :
    0 < h ∧ 2*r < h ∧ t < 0 ∧
      (h-2*r)*(b-c) = 2*r*t ∧ (h-2*r)*(b*c) = h*r^2 := by
  let p := length ((t,h) - (-b,0) : Point)
  let q := length ((t,h) - (c,0) : Point)
  have hp2 : p^2 = (t+b)^2+h^2 := by simp [p, length_sq]
  have hq2 : q^2 = (t-c)^2+h^2 := by simp [q, length_sq]
  exact incenter_data (p := p) (q := q) hb hc hh hr
    (Real.sqrt_nonneg _) hlt hp2 hq2 hB hC

/-- With D at the origin and BC horizontal, the hypotheses are exactly
the side inequality, incenter dot products, circle, secants and orthogonal foot.
The circle is written as x²+y²+(b-c)x+dy=bc, so it already contains B,C. -/
theorem coordinate_solution {b c t h r d y : ℝ} {X M H : Point}
    (hb : 0 < b) (hc : 0 < c) (hh : h ≠ 0) (hr : 0 < r)
    (hlt : length ((t,h) - (-b,0) : Point) < length ((t,h) - (c,0) : Point))
    (hB : b*(t+b)+r*h = b*length ((t,h) - (-b,0) : Point))
    (hC : c*(c-t)+r*h = c*length ((t,h) - (c,0) : Point))
    (ha : onCircle b c d (t,h))
    (hx : onCircle b c d X) (hx' : onLine (0,0) (t,h) X) (hx0 : X ≠ (t,h))
    (hm : onCircle b c d M) (hm' : onLine (0,r) (t,h) M) (hm0 : M ≠ (t,h))
    (hY : onLine M X (y,0)) (hH : onLine (0,r) (y,0) H)
    (hfoot : dot ((t,h) - H) ((y,0) - (0,r)) = 0) :
    angle (t,h) H (0,0) = angle (t,h) (0,r) (0,0) := by
  obtain ⟨hh',hr',ht,he,hf⟩ := coordinate_data hb hc hh hr hlt hB hC
  obtain ⟨α, rfl⟩ := hx'
  obtain ⟨β, rfl⟩ := hm'
  have hα : α ≠ 1 := by intro e; apply hx0; simp [e]
  have hβ : β ≠ 1 := by intro e; apply hm0; simp [e]
  have hcol : det (((y,0) : Point) - ((0,r) + β • (((t,h) : Point) - (0,r))))
      (((0,0) + α • (((t,h) : Point) - (0,0))) - ((0,r) + β • (((t,h) : Point) - (0,r)))) = 0 := by
    obtain ⟨l, hl⟩ := hY
    rw [hl, add_sub_cancel_left]
    simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  simp only [onCircle, det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul, zero_add, sub_zero] at ha hx hm hcol
  have hsec := secants (y := y) hb hc hh' ht he hf ha hx hm hα hβ (by linear_combination hcol)
  apply projection (x := H.1) (z := H.2) hr hr' ht hsec
  · obtain ⟨l, rfl⟩ := hH
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  · simp only [dot, Prod.fst_sub, Prod.snd_sub] at hfoot
    linear_combination hfoot

end Jyoya.Problem3
