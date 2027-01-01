module

public import TriangleData.Basic

/-!
The distance expansion is proved in Cartesian coordinates. The only bridge
from angles to lengths used here is the real inner product defining the
undirected angle. The construction fixes one side on the real axis.
-/

@[expose] public section
noncomputable section
namespace TriangleData

open Real
open scoped EuclideanGeometry RealInnerProductSpace

/-- Polarization in the plane, by coordinate expansion. -/
theorem polarization (x y z : Plane) :
    dist y z ^ 2 = dist z x ^ 2 + dist x y ^ 2 - 2 * ⟪y - x, z - x⟫ := by
  simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.inner,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

/-- Unfold the angle to arccos and justify the inverse by Cauchy–Schwarz.
The implication in the division step also covers a zero vector. -/
theorem angle_inner (x y z : Plane) :
    cos (∠ y x z) * (‖y - x‖ * ‖z - x‖) = ⟪y - x, z - x⟫ := by
  change cos (arccos (⟪y - x, z - x⟫ / (‖y - x‖ * ‖z - x‖))) * _ = _
  obtain ⟨lo, hi⟩ := abs_le.mp (abs_real_inner_div_norm_mul_norm_le_one (y - x) (z - x))
  rw [Real.cos_arccos lo hi]
  apply div_mul_cancel_of_imp
  intro hz
  rcases mul_eq_zero.mp hz with h | h
  · rw [norm_eq_zero.mp h, inner_zero_left]
  · rw [norm_eq_zero.mp h, inner_zero_right]

/-- The side equation at a vertex, derived here for arbitrary points. -/
theorem corner_equation (x y z : Plane) :
    dist y z ^ 2 = dist z x ^ 2 + dist x y ^ 2 -
      2 * dist z x * dist x y * cos (∠ y x z) := by
  have h := angle_inner x y z
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm y x] at h
  rw [polarization, ← h]
  ring

/-- Recover the actual, unsigned angle by injectivity on the specified interval. -/
theorem recover_angle (x y z : Plane) {a b c A : ℝ}
    (ha : dist y z = a) (hb : dist z x = b) (hc : dist x y = c)
    (hb0 : 0 < b) (hc0 : 0 < c) (hA : 0 < A) (hAπ : A < π)
    (eq : a ^ 2 = b ^ 2 + c ^ 2 - 2 * b * c * cos A) :
    ∠ y x z = A := by
  have e := corner_equation x y z
  rw [ha, hb, hc] at e
  have mem : ∠ y x z ∈ Set.Icc (0 : ℝ) π := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  apply Real.injOn_cos mem
    ⟨hA.le, hAπ.le⟩
  apply mul_left_cancel₀ (show 2 * b * c ≠ 0 by positivity)
  linarith only [e, eq]

/-- All three numerical equations follow from a realization. -/
theorem second_of_realizes {d : Data} {t : Triangle} (r : t.Realizes d) : d.Second := by
  unfold Data.Second
  rw [← r.a, ← r.b, ← r.c, ← r.A, ← r.B, ← r.C]
  exact ⟨corner_equation t.x t.y t.z, corner_equation t.y t.z t.x,
    corner_equation t.z t.x t.y⟩

/-- The positively oriented representative with X = 0 and Y = c. -/
def Data.canonical (d : Data) : Triangle :=
  ⟨0, (d.c : ℂ), ⟨d.b * cos d.A, d.b * sin d.A⟩⟩

/-- Construct a triangle with all six requested measurements. -/
theorem canonical_realizes (d : Data) (h : d.Valid) (s : d.Second) :
    d.canonical.Realizes d := by
  have hnd : d.canonical.Nondegenerate := by
    simpa [Triangle.Nondegenerate, Data.canonical] using
      (mul_pos h.hc (mul_pos h.hb (sin_pos_of_pos_of_lt_pi h.hA h.hAπ))).ne'
  have hc : dist d.canonical.x d.canonical.y = d.c := by
    simp [Data.canonical, Complex.norm_real, abs_of_pos h.hc]
  have hb : dist d.canonical.z d.canonical.x = d.b := by
    apply (sq_eq_sq₀ dist_nonneg h.hb.le).mp
    simp only [Data.canonical, dist_eq_norm, sub_zero, Complex.sq_norm, Complex.normSq_apply]
    linear_combination d.b ^ 2 * Real.sin_sq_add_cos_sq d.A
  have ha : dist d.canonical.y d.canonical.z = d.a := by
    apply (sq_eq_sq₀ dist_nonneg h.ha.le).mp
    rw [polarization d.canonical.x, hb, hc, s.1]
    simp only [Data.canonical, sub_zero, Complex.inner, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  exact ⟨hnd, ha, hb, hc,
    recover_angle _ _ _ ha hb hc h.hb h.hc h.hA h.hAπ s.1,
    recover_angle _ _ _ hb hc ha h.hc h.ha h.hB h.hBπ s.2.1,
    recover_angle _ _ _ hc ha hb h.ha h.hb h.hC h.hCπ s.2.2⟩

theorem realizable_iff_second (d : Data) (h : d.Valid) : d.Realizable ↔ d.Second :=
  ⟨fun ⟨_, r⟩ => second_of_realizes r, fun s => ⟨d.canonical, canonical_realizes d h s⟩⟩

end TriangleData
