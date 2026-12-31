import Mathlib.Geometry.Euclidean.Angle.Incenter
import Mathlib.Geometry.Euclidean.Circumcenter

/-! Metric characterizations of the incenter and uniqueness of the two circles.
An interior point has positive signed distances, ruling out the three excenters.
The circumcircle is unique as a sphere in the ambient Euclidean plane. -/

noncomputable section

namespace Jyoya.Problem3.Audit

open EuclideanGeometry Affine

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

variable (T : Triangle ℝ P)

/-- The supporting line of the side opposite vertex i. -/
def sideLine (i : Fin 3) : AffineSubspace ℝ P :=
  affineSpan ℝ (Set.range (T.faceOpposite i).points)

private theorem signed_pos {p : P} (hp : p ∈ T.interior) (i : Fin 3) :
    0 < T.signedInfDist i p := by
  obtain ⟨w, hw, hw', rfl⟩ := hp
  rw [T.signedInfDist_affineCombination i hw, ← dist_eq_norm_vsub]
  exact mul_pos (hw' i).1 (T.height_pos i)

theorem side_distance {p : P} (hp : p ∈ T.interior) (i : Fin 3) :
    Metric.infDist p (sideLine T i : Set P) = T.signedInfDist i p := by
  have h : p ∈ affineSpan ℝ (Set.range T.points) := Simplex.setInterior_subset_affineSpan hp
  rw [← abs_of_pos (signed_pos T hp i), Simplex.abs_signedInfDist_eq_dist_of_mem_affineSpan_range i h,
    Simplex.orthogonalProjectionSpan, dist_orthogonalProjection_eq_infDist]
  rfl

theorem incenter_iff {p : P} :
    (p ∈ T.interior ∧ ∃ r : ℝ, ∀ i, Metric.infDist p (sideLine T i : Set P) = r) ↔
      p = T.incenter := by
  constructor
  · rintro ⟨hp, r, h⟩
    have hspan : p ∈ affineSpan ℝ (Set.range T.points) := Simplex.setInterior_subset_affineSpan hp
    exact (T.exists_forall_signedInfDist_eq_iff_eq_incenter hspan).mp
      ⟨r, fun i => (side_distance T hp i).symm.trans (h i)⟩
  · rintro rfl
    exact ⟨T.incenter_mem_interior, T.inradius,
      fun i => (side_distance T T.incenter_mem_interior i).trans (T.signedInfDist_incenter i)⟩

theorem unique_incenter :
    ∃! p : P, p ∈ T.interior ∧ ∃ r : ℝ, ∀ i, Metric.infDist p (sideLine T i : Set P) = r :=
  ⟨_, (incenter_iff T).mpr rfl, fun _ => (incenter_iff T).mp⟩

theorem incircle_iff {C : Sphere P} :
    (C.center ∈ T.interior ∧ ∀ i, C.IsTangent (sideLine T i)) ↔ C = T.insphere := by
  constructor
  · rintro ⟨hp, ht⟩
    have he := (incenter_iff T).mp ⟨hp, C.radius, fun i => (ht i).infDist_eq_radius⟩
    have hr := (ht 0).infDist_eq_radius
    rw [side_distance T hp, he, T.signedInfDist_incenter] at hr
    exact Sphere.ext he hr.symm
  · rintro rfl
    exact ⟨T.incenter_mem_interior, fun i => (T.isTangentAt_insphere_touchpoint i).isTangent⟩

theorem unique_incircle :
    ∃! C : Sphere P, C.center ∈ T.interior ∧ ∀ i, C.IsTangent (sideLine T i) :=
  ⟨_, (incircle_iff T).mpr rfl, fun _ => (incircle_iff T).mp⟩

/-- The contact points are strictly inside the sides and are unique. -/
theorem incircle_touches_segments {C : Sphere P} :
    (C.center ∈ T.interior ∧ ∀ i, ∃! p : P, p ∈ (T.faceOpposite i).interior ∧
      C.IsTangentAt p (sideLine T i)) ↔ C = T.insphere := by
  constructor
  · rintro ⟨hp, h⟩
    exact (incircle_iff T).mp ⟨hp, fun i => ((h i).exists.choose_spec.2).isTangent⟩
  · rintro rfl
    refine ⟨T.incenter_mem_interior, fun i => ⟨T.touchpoint ∅ i, ⟨?_, ?_⟩, ?_⟩⟩
    · exact T.touchpoint_empty_mem_interior_faceOpposite i
    · exact T.isTangentAt_insphere_touchpoint i
    · exact fun _ h => h.2.eq_of_isTangentAt (T.isTangentAt_insphere_touchpoint i)

/-- For the closest supporting line the orthogonal foot must belong to the side
segment.  We do not assume this about the other two lines in an obtuse triangle. -/
private theorem nearest_foot {p : P} (hp : p ∈ T.interior) (i : Fin 3)
    (hi : ∀ j, T.signedInfDist i p ≤ T.signedInfDist j p) :
    ((T.faceOpposite i).orthogonalProjectionSpan p : P) ∈ (T.faceOpposite i).closedInterior := by
  let q : P := (T.faceOpposite i).orthogonalProjectionSpan p
  have hq : q ∈ sideLine T i := ((T.faceOpposite i).orthogonalProjectionSpan p).property
  have hi0 : T.signedInfDist i q = 0 := by
    rw [Simplex.signedInfDist]
    apply AffineSubspace.signedInfDist_apply_of_mem
    rwa [← T.range_faceOpposite_points i]
  have hd : dist q p = T.signedInfDist i p := by
    rw [dist_comm, ← side_distance T hp i]
    exact dist_orthogonalProjection_eq_infDist _ _
  have hj (j : Fin 3) : 0 ≤ T.signedInfDist j q := by
    have h : T.signedInfDist j p - T.signedInfDist j q ≤ dist q p := by
      rw [Simplex.signedInfDist, AffineSubspace.signedInfDist_def, signedDist_triangle_left]
      exact signedDist_le_dist _ _ _
    rw [hd] at h
    exact le_trans (sub_nonneg.mpr (hi j)) (sub_le_comm.mp h)
  have hspan : q ∈ affineSpan ℝ (Set.range T.points) := T.affineSpan_faceOpposite_le i hq
  change q ∈ (T.faceOpposite i).closedInterior
  obtain ⟨w, hw, h⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hspan
  rw [h, Simplex.faceOpposite, T.affineCombination_mem_closedInterior_face_iff_nonneg _ hw]
  constructor
  · intro j _
    have hn := hj j
    rw [h, T.signedInfDist_affineCombination j hw, ← dist_eq_norm_vsub] at hn
    exact nonneg_of_mul_nonneg_left hn (T.height_pos j)
  · rw [h, T.signedInfDist_affineCombination i hw, ← dist_eq_norm_vsub] at hi0
    have hi' := (mul_eq_zero.mp hi0).resolve_right (T.height_pos i).ne'
    simpa using hi'

private theorem line_le_segment (p : P) (i : Fin 3) :
    Metric.infDist p (sideLine T i : Set P) ≤ Metric.infDist p (T.faceOpposite i).closedInterior :=
  Metric.infDist_le_infDist_of_subset Simplex.closedInterior_subset_affineSpan
    ⟨T.touchpoint ∅ i,
      (T.faceOpposite i).interior_subset_closedInterior (T.touchpoint_empty_mem_interior_faceOpposite i)⟩

/-- Ordinary distances to the three closed side segments give the same center. -/
theorem incenter_segments_iff {p : P} :
    (p ∈ T.interior ∧ ∃ r : ℝ, ∀ i, Metric.infDist p (T.faceOpposite i).closedInterior = r) ↔
      p = T.incenter := by
  constructor
  · rintro ⟨hp, r, hr⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
      (fun j => T.signedInfDist j p) Finset.univ_nonempty
    have hm (j : Fin 3) : T.signedInfDist i p ≤ T.signedInfDist j p :=
      hi j (Finset.mem_univ _)
    have hri : r ≤ T.signedInfDist i p := by
      rw [← hr i, ← side_distance T hp i]
      exact (Metric.infDist_le_dist_of_mem (nearest_foot T hp i hm)).trans_eq
        (dist_orthogonalProjection_eq_infDist _ _)
    apply (incenter_iff T).mp
    refine ⟨hp, r, fun j => le_antisymm ((line_le_segment T p j).trans_eq (hr j)) ?_⟩
    rw [side_distance T hp j]
    exact hri.trans (hm j)
  · rintro rfl
    refine ⟨T.incenter_mem_interior, T.inradius, fun i => le_antisymm ?_ ?_⟩
    · exact (Metric.infDist_le_dist_of_mem ((T.faceOpposite i).interior_subset_closedInterior
        (T.touchpoint_empty_mem_interior_faceOpposite i))).trans_eq (T.dist_incenter i)
    · have h := line_le_segment T T.incenter i
      rwa [side_distance T T.incenter_mem_interior, T.signedInfDist_incenter] at h

theorem unique_incenter_segments :
    ∃! p : P, p ∈ T.interior ∧ ∃ r : ℝ, ∀ i, Metric.infDist p (T.faceOpposite i).closedInterior = r :=
  ⟨_, (incenter_segments_iff T).mpr rfl, fun _ => (incenter_segments_iff T).mp⟩

variable [hd : Fact (Module.finrank ℝ V = 2)]

theorem sideLine_eq {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    sideLine T i = line[ℝ, T.points j, T.points k] := by
  rw [sideLine, T.affineSpan_faceOpposite_eq_orthRadius_insphere,
    T.affineSpan_pair_eq_orthRadius_insphere hij hik hjk]

theorem circumcircle_iff {C : Sphere P} :
    (∀ i, T.points i ∈ C) ↔ C = T.circumsphere := by
  constructor
  · intro h
    let := FiniteDimensional.of_fact_finrank_eq_two (K := ℝ) (V := V)
    have hspan : C.center ∈ affineSpan ℝ (Set.range T.points) := by
      convert! AffineSubspace.mem_top ℝ V C.center
      rw [T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one]
      simp [hd.out]
    have he : ∀ i, dist (T.points i) C.center = C.radius := h
    exact Sphere.ext (T.eq_circumcenter_of_dist_eq hspan he)
      (T.eq_circumradius_of_dist_eq hspan he)
  · rintro rfl
    exact T.mem_circumsphere

theorem unique_circumcircle :
    ∃! C : Sphere P, ∀ i, T.points i ∈ C :=
  ⟨_, (circumcircle_iff T).mpr rfl, fun _ => (circumcircle_iff T).mp⟩

omit hd in
theorem radii_pos : 0 < T.insphere.radius ∧ 0 < T.circumsphere.radius :=
  ⟨T.inradius_pos, T.circumradius_pos⟩

end Jyoya.Problem3.Audit

