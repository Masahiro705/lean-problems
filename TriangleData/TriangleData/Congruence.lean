module

public import TriangleData.Basic

/-!
# Congruence in the Euclidean plane

After sending the first two points of each triangle to 0 and 1 by a
similarity, the last points agree up to complex conjugation. The two
scale factors cancel, giving an isometry of the entire plane. To show
uniqueness we recover an arbitrary point from its distances to three
noncollinear points by subtracting squared distances.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace TriangleData

/-- Two points with equal distances to 0 and 1 differ at most by reflection
in the real axis. The resulting isometry fixes both marked points. -/
private theorem align_normalized (p q : Plane) (h₀ : ‖p‖ = ‖q‖)
    (h₁ : ‖p - 1‖ = ‖q - 1‖) :
    ∃ e : Plane ≃ᵢ Plane, e 0 = 0 ∧ e 1 = 1 ∧ e p = q := by
  have h := congrArg (fun r : ℝ => r ^ 2) h₀
  have k := congrArg (fun r : ℝ => r ^ 2) h₁
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
    Complex.sub_im, Complex.one_im, sub_zero] at h k
  have hr : p.re = q.re := by linear_combination h / 2 - k / 2
  rw [hr, add_left_cancel_iff, mul_self_eq_mul_self_iff] at h
  rcases h with he | he
  · exact ⟨IsometryEquiv.refl _, rfl, rfl, Complex.ext hr he⟩
  · refine ⟨Complex.conjLIE.toIsometryEquiv, ?_, ?_, ?_⟩
    · exact map_zero (starRingEnd ℂ)
    · exact map_one (starRingEnd ℂ)
    · change conj p = q
      exact Complex.ext hr (by rw [Complex.conj_im, he, neg_neg])

/-- The three side lengths with a nonzero base determine a labelled triangle
up to an isometry of the whole plane. This also covers collinear triples. -/
theorem congruent_of_sides (t u : Triangle) (hc0 : 0 < dist t.x t.y)
    (ha : dist t.y t.z = dist u.y u.z) (hb : dist t.z t.x = dist u.z u.x)
    (hc : dist t.x t.y = dist u.x u.y) : t.Congruent u := by
  have ht : t.y - t.x ≠ 0 := sub_ne_zero.mpr (dist_pos.mp hc0).symm
  have hu : u.y - u.x ≠ 0 := sub_ne_zero.mpr (dist_pos.mp (hc ▸ hc0)).symm
  rw [dist_comm t.y t.z, dist_comm u.y u.z, dist_eq_norm, dist_eq_norm] at ha
  rw [dist_eq_norm, dist_eq_norm] at hb
  rw [dist_comm t.x t.y, dist_comm u.x u.y, dist_eq_norm, dist_eq_norm] at hc
  obtain ⟨e, e₀, e₁, ez⟩ := align_normalized
    ((t.z - t.x) / (t.y - t.x)) ((u.z - u.x) / (u.y - u.x))
    (by rw [Complex.norm_div, Complex.norm_div, hb, hc])
    (by rw [div_sub_one ht, div_sub_one hu, sub_sub_sub_cancel_right,
      sub_sub_sub_cancel_right, Complex.norm_div, Complex.norm_div, ha, hc])
  let f (p : Plane) := e ((p - t.x) / (t.y - t.x)) * (u.y - u.x) + u.x
  let g (p : Plane) := e.symm ((p - u.x) / (u.y - u.x)) * (t.y - t.x) + t.x
  have fg : ∀ p, f (g p) = p := by
    intro p
    unfold f g
    rw [add_sub_cancel_right, mul_div_cancel_right₀ _ ht, e.apply_symm_apply,
      div_mul_cancel₀ _ hu, sub_add_cancel]
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro p q
    unfold f
    rw [dist_eq_norm, add_sub_add_right_eq_sub, ← sub_mul, Complex.norm_mul,
      ← dist_eq_norm, e.dist_eq, dist_eq_norm, ← sub_div, sub_sub_sub_cancel_right,
      Complex.norm_div, ← hc, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ht), dist_eq_norm]
  refine ⟨IsometryEquiv.mk' f g fg hf, ?_, ?_, ?_⟩
  · change f t.x = u.x
    simp only [f, sub_self, zero_div, e₀, zero_mul, zero_add]
  · change f t.y = u.y
    simp only [f, div_self ht, e₁, one_mul, sub_add_cancel]
  · change f t.z = u.z
    simp only [f, ez, div_mul_cancel₀ _ hu, sub_add_cancel]

private theorem orthogonal_of_equidistant (p q x y : Plane)
    (hx : dist p x = dist q x) (hy : dist p y = dist q y) :
    (y.re - x.re) * (p.re - q.re) + (y.im - x.im) * (p.im - q.im) = 0 := by
  have h := congrArg (fun r : ℝ => r ^ 2) hx
  have k := congrArg (fun r : ℝ => r ^ 2) hy
  simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im] at h k
  linear_combination h / 2 - k / 2

/-- Distances to three noncollinear reference points determine a point. -/
theorem eq_of_three_distances (u : Triangle) (h : u.Nondegenerate) (p q : Plane)
    (hx : dist p u.x = dist q u.x) (hy : dist p u.y = dist q u.y)
    (hz : dist p u.z = dist q u.z) : p = q := by
  have a := orthogonal_of_equidistant p q u.x u.y hx hy
  have b := orthogonal_of_equidistant p q u.x u.z hx hz
  let D := (u.y.re - u.x.re) * (u.z.im - u.x.im) -
    (u.y.im - u.x.im) * (u.z.re - u.x.re)
  have hd : D ≠ 0 := h
  have hr : D * (p.re - q.re) = 0 := by
    unfold D
    linear_combination (u.z.im - u.x.im) * a - (u.y.im - u.x.im) * b
  have hi : D * (p.im - q.im) = 0 := by
    unfold D
    linear_combination (u.y.re - u.x.re) * b - (u.z.re - u.x.re) * a
  exact Complex.ext (sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left hd))
    (sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hd))

/-- For a noncollinear target, even the global isometry realizing the
labelled congruence is unique, with reflections allowed. -/
theorem unique_isometry_of_sides (t u : Triangle) (hc0 : 0 < dist t.x t.y)
    (ha : dist t.y t.z = dist u.y u.z) (hb : dist t.z t.x = dist u.z u.x)
    (hc : dist t.x t.y = dist u.x u.y) (h : u.Nondegenerate) :
    ∃! f : Plane ≃ᵢ Plane, f t.x = u.x ∧ f t.y = u.y ∧ f t.z = u.z := by
  obtain ⟨e, ex, ey, ez⟩ := congruent_of_sides t u hc0 ha hb hc
  refine ⟨e, ⟨ex, ey, ez⟩, ?_⟩
  rintro f ⟨fx, fy, fz⟩
  apply IsometryEquiv.ext
  intro p
  apply eq_of_three_distances u h
  · exact (show dist (f p) u.x = dist p t.x by rw [← fx, f.dist_eq]).trans
      (show dist (e p) u.x = dist p t.x by rw [← ex, e.dist_eq]).symm
  · exact (show dist (f p) u.y = dist p t.y by rw [← fy, f.dist_eq]).trans
      (show dist (e p) u.y = dist p t.y by rw [← ey, e.dist_eq]).symm
  · exact (show dist (f p) u.z = dist p t.z by rw [← fz, f.dist_eq]).trans
      (show dist (e p) u.z = dist p t.z by rw [← ez, e.dist_eq]).symm

end TriangleData
