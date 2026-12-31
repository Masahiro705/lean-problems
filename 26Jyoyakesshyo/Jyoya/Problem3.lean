import Jyoya.ThreeFrame

/-!
# 3. The angle at the foot of the perpendicular

The public theorem is stated in any Euclidean affine plane. Its triangle,
incenter, contact point, circumcircle, lines, orthogonal projection and
angles are Mathlib objects. ThreeFrame chooses coordinates based at D,
and ThreeCore contains the algebra of the two secants.
-/

noncomputable section
namespace Jyoya.Problem3

open EuclideanGeometry Affine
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

private theorem radius_iff (T : Triangle ℝ P) (Z : P) :
    ⟪Z -ᵥ T.touchpoint ∅ 0, T.incenter -ᵥ T.touchpoint ∅ 0⟫ = 0 ↔
    Z ∈ line[ℝ, T.points 1, T.points 2] := by
  rw [T.affineSpan_pair_eq_orthRadius_insphere (i₁ := 0) (by decide) (by decide) (by decide),
    Sphere.mem_orthRadius_iff_inner_left, T.insphere_center, ← neg_vsub_eq_vsub_rev T.incenter,
    inner_neg_right, neg_eq_zero]

private theorem vertex_off (T : Triangle ℝ P) :
    T.points 0 ∉ line[ℝ, T.points 1, T.points 2] := by
  have h := T.points_notMem_affineSpan_faceOpposite 0
  rw [T.affineSpan_faceOpposite_eq_orthRadius_insphere] at h
  rw [T.affineSpan_pair_eq_orthRadius_insphere (i₁ := 0) (by decide) (by decide) (by decide)]
  exact h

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
  have hbet : Sbtw ℝ B D C := T.sbtw_touchpoint_empty (by decide) (by decide) (by decide)
  have hBperp : ⟪B -ᵥ D, I -ᵥ D⟫ = 0 := (radius_iff T B).mpr (left_mem_affineSpan_pair _ _ _)
  have hCperp : ⟪C -ᵥ D, I -ᵥ D⟫ = 0 := (radius_iff T C).mpr (right_mem_affineSpan_pair _ _ _)
  have hb := dist_pos.mpr hbet.ne_left.symm
  have hc := dist_pos.mpr hbet.ne_right.symm
  have hr : 0 < dist I D := by rw [show dist I D = T.inradius from T.dist_incenter 0]; exact T.inradius_pos
  obtain ⟨e,hB,hC,hI⟩ := frame_exists D hbet hr hCperp hBperp
  obtain ⟨d,hcirc⟩ := xy_circle e D hb hc hB hC (T.mem_circumsphere 1) (T.mem_circumsphere 2)
  obtain ⟨t,h,hA⟩ : ∃ t h, xy e D A = (t,h) := ⟨_,_,rfl⟩
  have hD := xy_origin e D
  have hh : h ≠ 0 := by
    intro h0
    apply vertex_off T
    apply (radius_iff T A).mp
    rw [← xy_inner e D, hA, hI, hD, h0]
    simp [dot]
  have hbisB := contact_dot (I := I) (A := A) hb hBperp
    (bisect T (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide))
  have hbisC := contact_dot (I := I) (A := A) hc hCperp
    (bisect T (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide))
  rw [← xy_inner e D, hI, hA, hB] at hbisB
  rw [← xy_inner e D, hI, hA, hC] at hbisC
  have hy : xy e D Y = ((xy e D Y).1, 0) := by
    obtain ⟨k,hk⟩ := xy_line e D hY'
    rw [hB, hC] at hk
    rw [hk]
    simp
  obtain ⟨hH, horth⟩ := coe_orthogonalProjection_eq_iff_mem.mp hproj
  have hfoot : ⟪A -ᵥ H, Y -ᵥ I⟫ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp horth _ (AffineSubspace.vsub_mem_direction
      (right_mem_affineSpan_pair _ _ _) (left_mem_affineSpan_pair _ _ _))
  rw [← xy_inner e D, hA, hy, hI] at hfoot
  have hAX := hcirc A (T.mem_circumsphere 0)
  rw [hA] at hAX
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
  refine coordinate_solution (d := d) hb hc hh hr ?_ ?_ ?_ hAX
    (hcirc X hx) hXX ?_ (hcirc M hm) hMM ?_ hXY hHY hfoot
  · rw [← hA, ← hB, ← hC, xy_dist, xy_dist]
    exact hlt
  · rw [← hA, ← hB, xy_dist]
    simp only [dot, Prod.fst_sub, Prod.snd_sub] at hbisB
    linear_combination hbisB
  · rw [← hA, ← hC, xy_dist]
    simp only [dot, Prod.fst_sub, Prod.snd_sub] at hbisC
    linear_combination hbisC
  · rw [← hA]
    exact (xy_injective e D).ne hx0
  · rw [← hA]
    exact (xy_injective e D).ne hm0

end Jyoya.Problem3
