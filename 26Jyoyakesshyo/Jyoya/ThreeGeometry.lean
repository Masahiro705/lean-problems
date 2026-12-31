import Jyoya.ThreeIncidence
import Jyoya.ThreeSecants

/-! Existence and uniqueness in the affine plane, followed by the angle theorem
for arbitrary points satisfying the construction. -/

noncomputable section
namespace Jyoya.Problem3.Audit
open EuclideanGeometry Affine Real
open scoped RealInnerProductSpace
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private theorem bisect (T : Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∠ T.incenter (T.points i) (T.points k) = ∠ T.incenter (T.points i) (T.touchpoint ∅ k) := by
  rw [← (T.sbtw_touchpoint_empty hij hik hjk).angle_eq_right T.incenter]
  apply Affine.Simplex.angle_incenter_touchpoint_eq
  · apply mem_affineSpan
    rw [T.range_faceOpposite_points]
    exact ⟨i, hij, rfl⟩
  · apply mem_affineSpan
    rw [T.range_faceOpposite_points]
    exact ⟨i, hik, rfl⟩

private theorem contact_dot {B I A D : P} (hb : 0 < dist B D)
    (hp : ⟪B -ᵥ D, I -ᵥ D⟫ = 0)
    (he : ∠ I B A = ∠ I B D) :
    ⟪I -ᵥ B, A -ᵥ B⟫ = dist B D * dist A B := by
  have h₁ : ⟪I -ᵥ B, D -ᵥ B⟫ = dist B D ^ 2 := by
    rw [← vsub_sub_vsub_cancel_right I B D, ← neg_vsub_eq_vsub_rev B D, inner_neg_right,
      inner_sub_left, real_inner_comm (B -ᵥ D), hp, real_inner_self_eq_norm_sq, dist_eq_norm_vsub V]
    ring
  rw [inner_cos, dist_comm D B] at h₁
  rw [inner_cos, he]
  apply mul_left_cancel₀ hb.ne'
  linear_combination dist A B * h₁

variable [Fact (Module.finrank ℝ V = 2)]

private theorem vertex_off (T : Triangle ℝ P) :
    T.points 0 ∉ line[ℝ, T.points 1, T.points 2] := by
  have h := T.points_notMem_affineSpan_faceOpposite 0
  rw [T.affineSpan_faceOpposite_eq_orthRadius_insphere] at h
  rw [T.affineSpan_pair_eq_orthRadius_insphere (i₁ := 0) (by decide) (by decide) (by decide)]
  exact h

/-- Each second intersection is unique. For *any* such pair, MX is a line
and has a unique intersection with BC. That point is distinct from I and D. -/
def Incidences (T : Triangle ℝ P) : Prop :=
  (∃! X, Second T (T.touchpoint ∅ 0) X) ∧
  (∃! M, Second T T.incenter M) ∧
  ∀ X M, Second T (T.touchpoint ∅ 0) X → Second T T.incenter M →
    X ≠ M ∧ (∃! Y, Cross T X M Y) ∧
    ∀ Y, Cross T X M Y → Y ≠ T.incenter ∧ Y ≠ T.touchpoint ∅ 0 ∧
      Sbtw ℝ Y (T.points 1) (T.points 2)

omit [Fact (Module.finrank ℝ V = 2)] in
private theorem strict_order (e : Frame V) (D Y B C : P)
    {u v w : ℝ} (hY : xy e D Y = (u,0)) (hB : xy e D B = (v,0)) (hC : xy e D C = (w,0))
    (huv : u < v) (hvw : v < w) : Sbtw ℝ Y B C := by
  have hd (Q R : P) {a b : ℝ} (hq : xy e D Q = (a,0)) (hr : xy e D R = (b,0))
      (hab : a < b) : dist Q R = b-a := by
    rw [← xy_dist e D, hq, hr]
    simp [length, dot, ← sq, Real.sqrt_sq_eq_abs, abs_of_neg (sub_neg.mpr hab)]
  have hyb := hd Y B hY hB huv
  have hbc := hd B C hB hC hvw
  have hyc := hd Y C hY hC (huv.trans hvw)
  refine ⟨dist_add_dist_eq_iff.mp (by linarith), ?_, ?_⟩
  · exact (dist_pos.mp (by linarith : 0 < dist Y B)).symm
  · exact dist_pos.mp (by linarith : 0 < dist B C)

/-- Scalar uniqueness on the horizontal axis transfers to affine uniqueness. -/
private theorem axis (T : Triangle ℝ P) (e : Frame V) (D X M : P)
    (hr : 0 < dist T.incenter D) (hd : D = T.touchpoint ∅ 0)
    (hi : xy e D T.incenter = (0,dist T.incenter D))
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : xy e D (T.points 1) = (-b,0)) (hC : xy e D (T.points 2) = (c,0))
    (hex : ∃! y : ℝ, onLine (xy e D M) (xy e D X) (y,0))
    (hneg : ∀ y : ℝ, onLine (xy e D M) (xy e D X) (y,0) → y < -b) :
    (∃! Y, Cross T X M Y) ∧
    ∀ Y, Cross T X M Y → Y ≠ T.incenter ∧ Y ≠ T.touchpoint ∅ 0 ∧
      Sbtw ℝ Y (T.points 1) (T.points 2) := by
  have hbase (Z : P) : Z ∈ line[ℝ, T.points 1, T.points 2] ↔ (xy e D Z).2 = 0 := by
    have h := base_iff T Z
    rw [← hd, ← xy_inner e D, hi, xy_origin] at h
    simpa [dot, hr.ne'] using h.symm
  have prop (Z : P) (hz : Cross T X M Z) :
      onLine (xy e D M) (xy e D X) ((xy e D Z).1, 0) := by
    have hv := xy_line e D hz.1
    rw [← (hbase Z).mp hz.2]
    exact hv
  constructor
  · obtain ⟨y, hy, hu⟩ := hex
    obtain ⟨Y,hY⟩ := xy_onto e D (y,0)
    refine ⟨Y, ⟨(line_iff e D).mpr (by rw [hY]; exact hy), (hbase Y).mpr (by rw [hY])⟩, ?_⟩
    intro Z hz
    apply xy_injective e D
    rw [hY]
    exact Prod.ext (hu _ (prop Z hz)) ((hbase Z).mp hz.2)
  · intro Y hy
    have hyb := hneg _ (prop Y hy)
    have hlt := hyb.trans (neg_neg_of_pos hb)
    have hy0 : xy e D Y = ((xy e D Y).1,0) := Prod.ext rfl ((hbase Y).mp hy.2)
    refine ⟨?_, ?_, strict_order e D Y _ _ hy0 hB hC hyb (by linarith)⟩
    · intro he
      rw [he, hi] at hlt
      exact (lt_irrefl (0:ℝ)) hlt
    · intro he
      rw [he, ← hd, xy_origin] at hlt
      exact (lt_irrefl (0:ℝ)) hlt

/-- The same frame supplies all the metric data used for construction and angle equality. -/
private theorem chart (T : Triangle ℝ P)
    (hlt : dist (T.points 0) (T.points 1) < dist (T.points 0) (T.points 2)) :
    let A := T.points 0
    let B := T.points 1
    let C := T.points 2
    let D := T.touchpoint ∅ 0
    let I := T.incenter
    let b := dist B D
    let c := dist C D
    let r := dist I D
    ∃ (e : Frame V) (t h d : ℝ), 0 < b ∧ 0 < c ∧ 0 < r ∧ h ≠ 0 ∧
      xy e D A = (t,h) ∧ xy e D B = (-b,0) ∧ xy e D C = (c,0) ∧ xy e D I = (0,r) ∧
      (∀ Z : P, Z ∈ T.circumsphere ↔ onCircle b c d (xy e D Z)) ∧
      length ((t,h) - (-b,0) : Point) < length ((t,h) - (c,0) : Point) ∧
      b*(t+b)+r*h = b*length ((t,h) - (-b,0) : Point) ∧
      c*(c-t)+r*h = c*length ((t,h) - (c,0) : Point) ∧ onCircle b c d (t,h) := by
  let A := T.points 0
  let B := T.points 1
  let C := T.points 2
  let D := T.touchpoint ∅ 0
  let I := T.incenter
  have hbet : Sbtw ℝ B D C := T.sbtw_touchpoint_empty (by decide) (by decide) (by decide)
  have hBperp : ⟪B -ᵥ D, I -ᵥ D⟫ = 0 := (base_iff T B).mpr (left_mem_affineSpan_pair _ _ _)
  have hCperp : ⟪C -ᵥ D, I -ᵥ D⟫ = 0 := (base_iff T C).mpr (right_mem_affineSpan_pair _ _ _)
  have hb := dist_pos.mpr hbet.ne_left.symm
  have hc := dist_pos.mpr hbet.ne_right.symm
  have hr : 0 < dist I D := by rw [show dist I D = T.inradius from T.dist_incenter 0]; exact T.inradius_pos
  obtain ⟨e,hB,hC,hI⟩ := frame_exists D hbet hr hCperp hBperp
  obtain ⟨d,hcirc⟩ := circle_iff e D hb hc hB hC (T.mem_circumsphere 1) (T.mem_circumsphere 2)
  obtain ⟨t,h,hA⟩ : ∃ t h, xy e D A = (t,h) := ⟨_,_,rfl⟩
  have hD := xy_origin e D
  have hh : h ≠ 0 := by
    intro h0
    apply vertex_off T
    apply (base_iff T A).mp
    rw [← xy_inner e D, hA, hI, hD, h0]
    simp [dot]
  have hbisB := contact_dot (I := I) (A := A) hb hBperp
    (bisect T (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide))
  have hbisC := contact_dot (I := I) (A := A) hc hCperp
    (bisect T (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide))
  rw [← xy_inner e D, hI, hA, hB] at hbisB
  rw [← xy_inner e D, hI, hA, hC] at hbisC
  have hh' : length ((t,h) - (-dist B D,0) : Point) < length ((t,h) - (dist C D,0) : Point) := by
    rw [← hA, ← hB, ← hC, xy_dist, xy_dist]
    exact hlt
  have h₁ : dist B D*(t+dist B D)+dist I D*h =
      dist B D*length ((t,h) - (-dist B D,0) : Point) := by
    rw [← hA, ← hB, xy_dist]
    simp only [dot, Prod.fst_sub, Prod.snd_sub] at hbisB
    linear_combination hbisB
  have h₂ : dist C D*(dist C D-t)+dist I D*h =
      dist C D*length ((t,h) - (dist C D,0) : Point) := by
    rw [← hA, ← hC, xy_dist]
    simp only [dot, Prod.fst_sub, Prod.snd_sub] at hbisC
    linear_combination hbisC
  have hcirA := (hcirc A).mp (T.mem_circumsphere 0)
  rw [hA] at hcirA
  exact ⟨e,t,h,d,hb,hc,hr,hh,hA,hB,hC,hI,hcirc,hh',h₁,h₂,hcirA⟩

theorem construction (T : Triangle ℝ P)
    (hlt : dist (T.points 0) (T.points 1) < dist (T.points 0) (T.points 2)) :
    Incidences T ∧ π / 2 < ∠ (T.points 0) T.incenter (T.touchpoint ∅ 0) ∧
      ∠ (T.points 0) T.incenter (T.touchpoint ∅ 0) < π := by
  let A := T.points 0
  let B := T.points 1
  let C := T.points 2
  let D := T.touchpoint ∅ 0
  let I := T.incenter
  obtain ⟨e,t,h,d,hb,hc,hr,hh,hA,hB,hC,hI,hcirc,hh',h₁,h₂,hcirA⟩ := chart T hlt
  have hD := xy_origin e D
  obtain ⟨hs,ht⟩ := coordinate_strict hb hc hh hr hh' h₁ h₂
  obtain ⟨hX,hM,hcross⟩ := coordinate_construction hb hc hh hr hh' h₁ h₂ hcirA
  let E := Equiv.ofBijective (xy e D) ⟨xy_injective e D, xy_onto e D⟩
  let cond (q z : Point) := onCircle (dist B D) (dist C D) d z ∧ onLine q (t,h) z ∧ z ≠ (t,h)
  have cvt (Q Z : P) : Second T Q Z ↔ cond (xy e D Q) (xy e D Z) := by
    change Z ∈ T.circumsphere ∧ Z ∈ line[ℝ,A,Q] ∧ Z ≠ A ↔ _
    rw [hcirc, Set.pair_comm A Q, line_iff e D, ← (xy_injective e D).ne_iff, hA]
  have cx (Z : P) : Second T D Z ↔ cond (0,0) (E Z) := by
    rw [← hD]
    exact cvt D Z
  have cm (Z : P) : Second T I Z ↔ cond (0,dist I D) (E Z) := by
    rw [← hI]
    exact cvt I Z
  constructor
  · refine ⟨(E.existsUnique_congr (q := cond (0,0)) cx).mpr hX,
      (E.existsUnique_congr (q := cond (0,dist I D)) cm).mpr hM, ?_⟩
    intro X M hx hm
    have px := (cx X).mp hx
    have pm := (cm M).mp hm
    obtain ⟨hne, hex, _⟩ := hcross _ _ px pm
    refine ⟨fun he => hne (congrArg E he), axis T e D X M hr rfl hI hb hc hB hC hex ?_⟩
    intro y hy
    exact coordinate_extension hb hc hh hr hh' h₁ h₂ hcirA
      px.1 px.2.1 px.2.2 pm.1 pm.2.1 pm.2.2 hy
  · change π / 2 < ∠ A I D ∧ ∠ A I D < π
    rw [← xy_angle e D, hA, hI, hD]
    exact obtuse hr hs ht

end Jyoya.Problem3.Audit

namespace Jyoya.Problem3
open Audit EuclideanGeometry Affine Real
open scoped RealInnerProductSpace
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]

/-- Let the vertices of T be A,B,C in that order.  X and M are the
second intersections of AD and AI with the circumcircle, Y is on MX and BC,
and H is the orthogonal projection of A on IY. -/
theorem solution (T : Triangle ℝ P) {X M Y H : P}
    (hlt : dist (T.points 0) (T.points 1) < dist (T.points 0) (T.points 2))
    (hx : X ∈ T.circumsphere) (hx' : X ∈ line[ℝ, T.points 0, T.touchpoint ∅ 0])
    (hx0 : X ≠ T.points 0)
    (hm : M ∈ T.circumsphere) (hm' : M ∈ line[ℝ, T.points 0, T.incenter])
    (hm0 : M ≠ T.points 0)
    (hY : Y ∈ line[ℝ, M, X]) (hY' : Y ∈ line[ℝ, T.points 1, T.points 2])
    (hproj : (orthogonalProjection line[ℝ, T.incenter, Y] (T.points 0) : P) = H) :
    ∠ (T.points 0) H (T.touchpoint ∅ 0) =
      ∠ (T.points 0) T.incenter (T.touchpoint ∅ 0) := by
  let A := T.points 0
  let B := T.points 1
  let C := T.points 2
  let D := T.touchpoint ∅ 0
  let I := T.incenter
  obtain ⟨e,t,h,d,hb,hc,hr,hh,hA,hB,hC,hI,hcirc,hh',h₁,h₂,hcirA⟩ := chart T hlt
  have hD := xy_origin e D
  have hy : xy e D Y = ((xy e D Y).1, 0) := by
    obtain ⟨k,hk⟩ := xy_line e D hY'
    rw [hB, hC] at hk
    rw [hk]
    simp
  obtain ⟨hH,hfoot⟩ := (foot_iff T Y H).mpr hproj
  rw [← xy_inner e D, hA, hy, hI] at hfoot
  have hXX := xy_line e D (show X ∈ line[ℝ,D,A] by rw [Set.pair_comm]; exact hx')
  have hMM := xy_line e D (show M ∈ line[ℝ,I,A] by rw [Set.pair_comm]; exact hm')
  have hXY := xy_line e D hY
  have hHY := xy_line e D hH
  rw [hD, hA] at hXX
  rw [hI, hA] at hMM
  rw [hy] at hXY
  rw [hy, hI] at hHY
  change ∠ A H D = ∠ A I D
  rw [← xy_angle e D, ← xy_angle e D A I D, hA, hI, hD]
  refine coordinate_solution (d := d) hb hc hh hr hh' h₁ h₂ hcirA
    ((hcirc X).mp hx) hXX ?_ ((hcirc M).mp hm) hMM ?_ hXY hHY hfoot
  · rw [← hA]
    exact (xy_injective e D).ne hx0
  · rw [← hA]
    exact (xy_injective e D).ne hm0

namespace Audit

/-- Deduce that the perpendicular gives nonzero rays.
The conclusion includes the angle bounds to rule out the zero-vector convention. -/
theorem conclusion (T : Triangle ℝ P)
    (hlt : dist (T.points 0) (T.points 1) < dist (T.points 0) (T.points 2))
    {X M Y H : P} (hx : Second T (T.touchpoint ∅ 0) X) (hm : Second T T.incenter M)
    (hy : Cross T X M Y) (hh : Foot T Y H) :
    H ≠ T.points 0 ∧ H ≠ T.touchpoint ∅ 0 ∧
    π / 2 < ∠ (T.points 0) H (T.touchpoint ∅ 0) ∧
    ∠ (T.points 0) H (T.touchpoint ∅ 0) < π ∧
    ∠ (T.points 0) H (T.touchpoint ∅ 0) =
      ∠ (T.points 0) T.incenter (T.touchpoint ∅ 0) := by
  have he := Jyoya.Problem3.solution T hlt hx.1 hx.2.1 hx.2.2 hm.1 hm.2.1 hm.2.2
    hy.1 hy.2 ((foot_iff T Y H).mp hh)
  have h := (construction T hlt).2
  rw [← he] at h
  refine ⟨?_, ?_, h.1, h.2, he⟩
  · intro h'
    simpa [h'] using h.1
  · intro h'
    simpa [h'] using h.1

end Audit
end Jyoya.Problem3
