module

public import TriangleData.Geometry

/-! Connect the coordinate test with affine noncollinearity and recover
domain restrictions from the measured geometry alone. -/

@[expose] public section
noncomputable section
namespace TriangleData

open Real
open scoped EuclideanGeometry RealInnerProductSpace

/-- Use a nonzero coordinate to find the scalar multiple. -/
private theorem dependent_vectors (v w : Plane) (h : v.re * w.im - v.im * w.re = 0)
    (hv : v ≠ 0) : ∃ r : ℝ, w = r • v := by
  by_cases he : v.re = 0
  · have hi : v.im ≠ 0 := fun hz => hv (Complex.ext he hz)
    refine ⟨w.im / v.im, Complex.ext ?_ ?_⟩
    · rw [Complex.smul_re, he, smul_zero]
      exact (mul_eq_zero.mp (show v.im * w.re = 0 by simpa [he] using h)).resolve_left hi
    · rw [Complex.smul_im, smul_eq_mul, div_mul_cancel₀ _ hi]
  · refine ⟨w.re / v.re, Complex.ext ?_ ?_⟩
    · rw [Complex.smul_re, smul_eq_mul, div_mul_cancel₀ _ he]
    · rw [Complex.smul_im, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff he]
      linear_combination h

/-- The determinant predicate is exactly Mathlib noncollinearity of the three points. -/
theorem nondegenerate_iff (t : Triangle) :
    t.Nondegenerate ↔ ¬ Collinear ℝ ({t.x, t.y, t.z} : Set Plane) := by
  have hx : t.x ∈ ({t.x, t.y, t.z} : Set Plane) := by simp
  rw [Triangle.Nondegenerate, ne_eq]
  apply not_congr
  constructor
  · intro hd
    by_cases he : t.y = t.x
    · rw [he, Set.insert_eq_of_mem (by simp)]
      exact collinear_pair _ _ _
    obtain ⟨r, hr⟩ := dependent_vectors (t.y - t.x) (t.z - t.x)
      (by simpa only [Complex.sub_re, Complex.sub_im] using hd) (sub_ne_zero.mpr he)
    refine (collinear_iff_of_mem hx).mpr ⟨t.y - t.x, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨r, by rw [vadd_eq_add, ← hr, sub_add_cancel]⟩
  · intro h
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem hx).mp h
    obtain ⟨r, hr⟩ := hv t.y (by simp)
    obtain ⟨s, hs⟩ := hv t.z (by simp)
    rw [hr, hs]
    simp only [vadd_eq_add, Complex.add_re, Complex.add_im, add_sub_cancel_right,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring

/-- The coordinate determinant is invariant under cyclic permutation. -/
theorem rotate_nondegenerate {x y z : Plane} (h : (Triangle.mk x y z).Nondegenerate) :
    (Triangle.mk y z x).Nondegenerate := by
  simp only [Triangle.Nondegenerate] at h ⊢
  intro e
  apply h
  linear_combination e

/-- Strict angle bounds follow from the planar Gram determinant identity. -/
theorem strict_angle {x y z : Plane} (h : (Triangle.mk x y z).Nondegenerate) :
    0 < ∠ y x z ∧ ∠ y x z < π := by
  have hd : ⟪y - x, z - x⟫ ^ 2 < (‖y - x‖ * ‖z - x‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.inner, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.sub_re, Complex.sub_im]
    simp only [Triangle.Nondegenerate] at h
    linarith only [sq_pos_of_ne_zero h]
  rw [← angle_inner] at hd
  have lo : 0 ≤ ∠ y x z := Real.arccos_nonneg _
  have hi : ∠ y x z ≤ π := Real.arccos_le_pi _
  exact ⟨lo.lt_of_ne (fun e => by simp [← e] at hd),
    hi.lt_of_ne (fun e => by simp [e] at hd)⟩

/-- Realizations automatically satisfy all nine range assumptions. -/
theorem valid_of_realizes {t : Triangle} {d : Data} (r : t.Realizes d) : d.Valid := by
  have n := (nondegenerate_iff t).mp r.nd
  have nx : (Triangle.mk t.x t.y t.z).Nondegenerate := r.nd
  have ny := rotate_nondegenerate nx
  have nz := rotate_nondegenerate ny
  have ax := strict_angle nx
  have ay := strict_angle ny
  have az := strict_angle nz
  rw [r.A] at ax
  rw [r.B] at ay
  rw [r.C] at az
  exact ⟨r.a ▸ dist_pos.mpr (ne₂₃_of_not_collinear n),
    r.b ▸ dist_pos.mpr (ne₁₃_of_not_collinear n).symm,
    r.c ▸ dist_pos.mpr (ne₁₂_of_not_collinear n),
    ax.1, ay.1, az.1, ax.2, ay.2, az.2⟩

/-- No domain premise is needed when the restrictions are included on the right. -/
theorem realizable_iff_valid_second (d : Data) : d.Realizable ↔ d.Valid ∧ d.Second :=
  ⟨fun ⟨_, r⟩ => ⟨valid_of_realizes r, second_of_realizes r⟩,
    fun ⟨h, s⟩ => ⟨d.canonical, canonical_realizes d h s⟩⟩

end TriangleData
