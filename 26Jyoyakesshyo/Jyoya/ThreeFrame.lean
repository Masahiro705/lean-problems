import Jyoya.ThreeCore
import Mathlib.Geometry.Euclidean.Angle.Incenter
import Mathlib.Geometry.Euclidean.Circumcenter
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Transport the coordinate argument along an orthonormal frame at the contact point. -/

noncomputable section
namespace Jyoya.Problem3

open EuclideanGeometry
open scoped RealInnerProductSpace

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

abbrev Frame (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  OrthonormalBasis (Fin 2) ℝ V

def xy (e : Frame V) (D Z : P) : Point :=
  (⟪e 0, Z -ᵥ D⟫, ⟪e 1, Z -ᵥ D⟫)

variable (e : Frame V) (D : P)

@[simp] theorem xy_origin : xy e D D = (0,0) := by simp [xy]

theorem xy_inner (A B C E : P) :
    dot (xy e D A - xy e D B) (xy e D C - xy e D E) = ⟪A -ᵥ B, C -ᵥ E⟫ := by
  have hv := e.sum_inner_mul_inner (A -ᵥ B) (C -ᵥ E)
  rw [Fin.sum_univ_two, real_inner_comm (e 0), real_inner_comm (e 1)] at hv
  simpa only [xy, dot, Prod.fst_sub, Prod.snd_sub, ← inner_sub_right, vsub_sub_vsub_cancel_right]
    using hv

theorem xy_dist (A B : P) :
    length (xy e D A - xy e D B) = dist A B := by
  rw [length, xy_inner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), dist_eq_norm_vsub V]

theorem xy_injective : Function.Injective (xy e D) := by
  intro A B h
  apply dist_eq_zero.mp
  rw [← xy_dist e D, h, sub_self]
  simp [length, dot]

theorem xy_angle (A B C : P) :
    angle (xy e D A) (xy e D B) (xy e D C) = ∠ A B C := by
  rw [angle, xy_inner, xy_dist, xy_dist, dist_eq_norm_vsub V, dist_eq_norm_vsub V,
    EuclideanGeometry.angle, InnerProductGeometry.angle]

private theorem xy_lineMap (A B : P) (k : ℝ) :
    xy e D (AffineMap.lineMap A B k) = xy e D A + k • (xy e D B - xy e D A) := by
  rw [AffineMap.lineMap_apply, add_comm]
  ext <;> simp only [xy, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul, vadd_vsub_assoc, inner_add_right,
    real_inner_smul_right, ← inner_sub_right, vsub_sub_vsub_cancel_right]

theorem xy_line {A B X : P} (h : X ∈ line[ℝ, A, B]) :
    onLine (xy e D A) (xy e D B) (xy e D X) := by
  obtain ⟨k, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  exact ⟨k, xy_lineMap e D A B k⟩

namespace Audit

theorem line_iff {U W Z : P} :
    Z ∈ line[ℝ,U,W] ↔ onLine (xy e D U) (xy e D W) (xy e D Z) := by
  refine ⟨xy_line e D, ?_⟩
  rintro ⟨k,hk⟩
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨k, xy_injective e D ?_⟩
  rw [hk, xy_lineMap]

theorem circle_iff {B C : P} {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : xy e D B = (-b,0)) (hC : xy e D C = (c,0)) {S : Sphere P}
    (hBS : B ∈ S) (hCS : C ∈ S) :
    ∃ d, ∀ Z : P, Z ∈ S ↔ onCircle b c d (xy e D Z) := by
  let u := (xy e D S.center).1
  let v := (xy e D S.center).2
  have hn : 0 ≤ S.radius := (mem_sphere.mp hBS) ▸ dist_nonneg
  have hdist (Z : P) :
      ((xy e D Z).1-u)^2 + ((xy e D Z).2-v)^2 = (dist Z S.center)^2 := by
    rw [← xy_dist e D, length_sq]
    rfl
  have h₁ := hdist B
  have h₂ := hdist C
  rw [hB, mem_sphere.mp hBS] at h₁
  rw [hC, mem_sphere.mp hCS] at h₂
  have hu : 2*u = c-b := by
    apply mul_left_cancel₀ (show b+c ≠ 0 by positivity)
    linear_combination h₁ - h₂
  refine ⟨-2*v, fun Z ↦ ?_⟩
  rw [mem_sphere, ← sq_eq_sq₀ dist_nonneg hn, ← hdist]
  unfold onCircle
  constructor
  · intro hz
    linear_combination hz - h₁ + ((xy e D Z).1+b)*hu
  · intro hz
    linear_combination hz + h₁ - ((xy e D Z).1+b)*hu

end Audit

theorem xy_circle {B C : P} {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : xy e D B = (-b,0)) (hC : xy e D C = (c,0)) {S : Sphere P}
    (hBS : B ∈ S) (hCS : C ∈ S) :
    ∃ d, ∀ Z ∈ S, onCircle b c d (xy e D Z) := by
  obtain ⟨d, hd⟩ := Audit.circle_iff e D hb hc hB hC hBS hCS
  exact ⟨d, fun Z hz => (hd Z).mp hz⟩

theorem inner_cos (A B C : P) :
    ⟪A -ᵥ B, C -ᵥ B⟫ = Real.cos (∠ A B C) * (dist A B * dist C B) := by
  rw [dist_eq_norm_vsub V, dist_eq_norm_vsub V, EuclideanGeometry.angle,
    InnerProductGeometry.cos_angle_mul_norm_mul_norm]

variable [Fact (Module.finrank ℝ V = 2)]

/-- Orthonormalize DC and DI, which are perpendicular by tangency. -/
theorem frame_exists {B C I : P} (hbet : Sbtw ℝ B D C) (hr : 0 < dist I D)
    (hp : ⟪C -ᵥ D, I -ᵥ D⟫ = 0) (hp' : ⟪B -ᵥ D, I -ᵥ D⟫ = 0) :
    ∃ e : Frame V, xy e D B = (-dist B D,0) ∧ xy e D C = (dist C D,0) ∧
      xy e D I = (0,dist I D) := by
  have hc := dist_pos.mpr hbet.ne_right.symm
  let f : Fin 2 → V := ![(dist C D)⁻¹ • (C -ᵥ D), (dist I D)⁻¹ • (I -ᵥ D)]
  have hn : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hc, abs_of_pos hr, inv_mul_cancel₀ hc.ne', inv_mul_cancel₀ hr.ne',
        ← dist_eq_norm_vsub, hp, real_inner_comm (C -ᵥ D) (I -ᵥ D)]
  have ht := hn.linearIndependent.span_eq_top_of_card_eq_finrank
    (by simpa using (Fact.out : Module.finrank ℝ V = 2).symm)
  let e := OrthonormalBasis.mk hn ht.ge
  have hcb : ⟪C -ᵥ D, B -ᵥ D⟫ = -(dist C D * dist B D) := by
    rw [inner_cos, hbet.symm.angle₁₂₃_eq_pi, Real.cos_pi, neg_one_mul]
  refine ⟨e, ?_, ?_, ?_⟩ <;>
    simp [xy, e, OrthonormalBasis.coe_mk, f, real_inner_smul_left,
      ← dist_eq_norm_vsub, hp, hp', hcb, real_inner_comm (C -ᵥ D) (I -ᵥ D),
      real_inner_comm (B -ᵥ D) (I -ᵥ D)] <;> field_simp

end Jyoya.Problem3
