import Jyoya.ThreeFrame

/-! Intrinsic point predicates, surjectivity of the frame, and strict angle bounds. -/

noncomputable section
namespace Jyoya.Problem3.Audit
open EuclideanGeometry Affine Real
open scoped RealInnerProductSpace
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

def Second (T : Triangle ℝ P) (Q Z : P) : Prop :=
  Z ∈ T.circumsphere ∧ Z ∈ line[ℝ, T.points 0, Q] ∧ Z ≠ T.points 0

def Cross (T : Triangle ℝ P) (X M Y : P) : Prop :=
  Y ∈ line[ℝ, M, X] ∧ Y ∈ line[ℝ, T.points 1, T.points 2]

def Foot (T : Triangle ℝ P) (Y H : P) : Prop :=
  H ∈ line[ℝ, T.incenter, Y] ∧ ⟪T.points 0 -ᵥ H, Y -ᵥ T.incenter⟫ = 0

theorem foot_iff (T : Triangle ℝ P) (Y H : P) :
    Foot T Y H ↔ (orthogonalProjection line[ℝ, T.incenter, Y] (T.points 0) : P) = H := by
  rw [Foot, coe_orthogonalProjection_eq_iff_mem, direction_affineSpan, vectorSpan_pair,
    Submodule.mem_orthogonal_singleton_iff_inner_left, ← neg_vsub_eq_vsub_rev Y T.incenter,
    inner_neg_right, neg_eq_zero]

theorem foot_unique (T : Triangle ℝ P) (Y : P) : ∃! H, Foot T Y H := by
  exact ⟨_, (foot_iff T Y _).mpr rfl, fun H h => ((foot_iff T Y H).mp h).symm⟩

variable (e : Frame V) (D : P)

theorem xy_onto : Function.Surjective (xy e D) := by
  rintro ⟨x,y⟩
  refine ⟨(x • e 0 + y • e 1) +ᵥ D, ?_⟩
  simp [xy, inner_add_right, real_inner_smul_right, e.inner_eq_ite]

theorem obtuse {t h r : ℝ} (hr : 0 < r) (hh : 2*r < h) (ht : t < 0) :
    π / 2 < Jyoya.Problem3.angle (t,h) (0,r) (0,0) ∧
    Jyoya.Problem3.angle (t,h) (0,r) (0,0) < π := by
  let u := Real.sqrt (t*t + (h-r)*(h-r))
  have hhr : 0 < h-r := by linarith
  have hlen : h-r < u := (Real.lt_sqrt hhr.le).2 (by nlinarith [sq_pos_of_neg ht])
  have hu : 0 < u := hhr.trans hlen
  have hl : length ((0,0) - (0,r) : Point) = r := by
    simp [length, dot, ← sq, Real.sqrt_sq hr.le]
  rw [Jyoya.Problem3.angle, hl,
    show length ((t,h) - (0,r) : Point) = u by simp [length, dot, u],
    show dot ((t,h) - (0,r)) ((0,0) - (0,r)) = -(h-r)*r by simp [dot]; ring]
  rw [← not_le, Real.arccos_le_pi_div_two, not_le, Real.arccos_lt_pi]
  exact ⟨div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hhr) hr) (by positivity),
    (lt_div_iff₀ (by positivity : 0 < u*r)).mpr (by nlinarith [mul_lt_mul_of_pos_right hlen hr])⟩

variable [Fact (Module.finrank ℝ V = 2)]

theorem contact (T : Triangle ℝ P) :
    Sbtw ℝ (T.points 1) (T.touchpoint ∅ 0) (T.points 2) ∧
    (∀ Z, Z ∈ T.insphere ∧ Wbtw ℝ (T.points 1) Z (T.points 2) ↔ Z = T.touchpoint ∅ 0) := by
  have h : Sbtw ℝ (T.points 1) (T.touchpoint ∅ 0) (T.points 2) :=
    T.sbtw_touchpoint_empty (by decide) (by decide) (by decide)
  have hd : dist (T.touchpoint ∅ 0) T.insphere.center = T.insphere.radius := by
    rw [T.insphere_center, T.insphere_radius, dist_comm, T.dist_incenter]
  refine ⟨h, fun Z => ⟨?_, ?_⟩⟩
  · rintro ⟨hs, hz⟩
    have hm := hz.mem_affineSpan
    rw [T.affineSpan_pair_eq_orthRadius_insphere (i₁ := 0) (by decide) (by decide) (by decide)] at hm
    have hmem : Z ∈ (T.insphere ∩ T.insphere.orthRadius (T.touchpoint ∅ 0) : Set P) :=
      ⟨hs, hm⟩
    rw [Sphere.inter_orthRadius_eq_singleton_of_dist_eq_radius (s := T.insphere) hd] at hmem
    exact hmem
  · rintro rfl
    exact ⟨mem_sphere.mpr hd, h.wbtw⟩

theorem base_iff (T : Triangle ℝ P) (Z : P) :
    ⟪Z -ᵥ T.touchpoint ∅ 0, T.incenter -ᵥ T.touchpoint ∅ 0⟫ = 0 ↔
    Z ∈ line[ℝ, T.points 1, T.points 2] := by
  rw [T.affineSpan_pair_eq_orthRadius_insphere (i₁ := 0) (by decide) (by decide) (by decide),
    Sphere.mem_orthRadius_iff_inner_left, T.insphere_center, ← neg_vsub_eq_vsub_rev T.incenter,
    inner_neg_right, neg_eq_zero]

end Jyoya.Problem3.Audit
