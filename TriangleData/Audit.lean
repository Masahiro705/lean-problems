import TriangleData

open TriangleData Real
open scoped EuclideanGeometry

-- Independently expand the geometry, including the order of the six measurements.
example (a b c A B C : ℝ) (x y z : ℂ) :
    Matches a b c A B C x y z ↔
      (¬Collinear ℝ ({x, y, z} : Set ℂ)) ∧
      dist y z = a ∧ dist z x = b ∧ dist x y = c ∧
      ∠ y x z = A ∧ ∠ z y x = B ∧ ∠ x z y = C := Iff.rfl

-- The five entries are explicit. In particular only the sine and quadratic
-- tests require the angle sum as part of the test.
example (a b c A B C : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha' : 0 < A) (hb' : 0 < B) (hc' : 0 < C) (haπ : A < π) (hbπ : B < π) (hcπ : C < π) :
    List.TFAE [
      ∃ x y z : ℂ, (¬Collinear ℝ ({x, y, z} : Set ℂ)) ∧
        dist y z = a ∧ dist z x = b ∧ dist x y = c ∧
        ∠ y x z = A ∧ ∠ z y x = B ∧ ∠ x z y = C,
      A + B + C = π ∧ a / sin A = b / sin B ∧ b / sin B = c / sin C,
      a = b * cos C + c * cos B ∧ b = c * cos A + a * cos C ∧ c = a * cos B + b * cos A,
      a ^ 2 = b ^ 2 + c ^ 2 - 2 * b * c * cos A ∧
        b ^ 2 = c ^ 2 + a ^ 2 - 2 * c * a * cos B ∧
        c ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b * cos C,
      A + B + C = π ∧
        a ^ 2 + b ^ 2 + c ^ 2 = 2 * (b * c * cos A + c * a * cos B + a * b * cos C)] ∧
    (∀ x y z u v w : ℂ, Matches a b c A B C x y z → Matches a b c A B C u v w →
      ∃! f : ℂ ≃ᵢ ℂ, f x = u ∧ f y = v ∧ f z = w) :=
  full a b c A B C ha hb hc ha' hb' hc' haπ hbπ hcπ

example (t u : Triangle) : congruence.r t u ↔
    ∃ f : ℂ ≃ᵢ ℂ, f t.x = u.x ∧ f t.y = u.y ∧ f t.z = u.z := Iff.rfl

example (d : Data) : (d.Valid ∧ d.Sum ∧ d.Quad) ↔
    ∃! q : Quotient congruence, ∃ t : Triangle, t.Realizes d ∧ Quotient.mk congruence t = q :=
  quad_iff_unique_class d

-- Exact non-vacuity checks. The third angles are respectively right and obtuse.
example : (Data.mk 3 4 5 (arccos (4/5)) (arccos (3/5)) (π/2)).Realizable := by
  apply (realizable_iff_valid_second _).mpr
  constructor
  · constructor <;> first
      | exact pi_div_two_pos
      | exact half_lt_self pi_pos
      | norm_num [arccos_pos, arccos_lt_pi]
  · have a : cos (arccos (4/5)) = 4/5 := cos_arccos (by norm_num) (by norm_num)
    have b : cos (arccos (3/5)) = 3/5 := cos_arccos (by norm_num) (by norm_num)
    norm_num [Data.Second, a, b, cos_pi_div_two]

example : (Data.mk 3 5 7 (arccos (13/14)) (arccos (11/14)) (arccos (-(1/2)))).Realizable := by
  apply (realizable_iff_valid_second _).mpr
  constructor
  · constructor <;> norm_num [arccos_pos, arccos_lt_pi]
  · have a : cos (arccos (13/14)) = 13/14 := cos_arccos (by norm_num) (by norm_num)
    have b : cos (arccos (11/14)) = 11/14 := cos_arccos (by norm_num) (by norm_num)
    have c : cos (arccos (-(1/2))) = -(1/2) := cos_arccos (by norm_num) (by norm_num)
    norm_num [Data.Second, a, b, c]

#print axioms TriangleData.first_iff_second
#print axioms TriangleData.second_iff_sine
#print axioms TriangleData.quad_factor
#print axioms TriangleData.second_iff_quad
#print axioms TriangleData.sine_without_sum
#print axioms TriangleData.quad_without_sum
#print axioms TriangleData.sine_and_quad_without_sum
#print axioms TriangleData.congruent_of_sides
#print axioms TriangleData.eq_of_three_distances
#print axioms TriangleData.unique_isometry_of_sides
#print axioms TriangleData.polarization
#print axioms TriangleData.angle_inner
#print axioms TriangleData.corner_equation
#print axioms TriangleData.recover_angle
#print axioms TriangleData.second_of_realizes
#print axioms TriangleData.canonical_realizes
#print axioms TriangleData.realizable_iff_second
#print axioms TriangleData.nondegenerate_iff
#print axioms TriangleData.rotate_nondegenerate
#print axioms TriangleData.strict_angle
#print axioms TriangleData.valid_of_realizes
#print axioms TriangleData.realizable_iff_valid_second
#print axioms TriangleData.unique_isometry
#print axioms TriangleData.unique_class_iff
#print axioms TriangleData.characterization
#print axioms TriangleData.quad_iff_unique_class
#print axioms TriangleData.strict_inequalities
#print axioms TriangleData.matches_iff
#print axioms TriangleData.full
