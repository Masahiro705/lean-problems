module

public import TriangleData.Analytic
public import TriangleData.Congruence
public import TriangleData.Nondegenerate
public import TriangleData.WeakTriangle
public import TriangleData.ExactExamples

/-! # Characterization of labelled Euclidean triangle data

The six-way equivalence uses independent inputs. We also prove literal unique
existence in a quotient and unique existence of an ambient isometry for any
two realizations. The final statement expands the geometric and numeric tests.
-/

@[expose] public section
noncomputable section
namespace TriangleData
open Real
open scoped EuclideanGeometry

/-- The equivalence relation acts on labelled vertices, allowing reflections. -/
def congruence : Setoid Triangle where
  r := Triangle.Congruent
  iseqv := by
    constructor
    · exact fun _ => ⟨IsometryEquiv.refl _, rfl, rfl, rfl⟩
    · rintro t u ⟨e, hx, hy, hz⟩
      exact ⟨e.symm, by rw [← hx, e.symm_apply_apply], by rw [← hy, e.symm_apply_apply],
        by rw [← hz, e.symm_apply_apply]⟩
    · rintro t u v ⟨f, fx, fy, fz⟩ ⟨g, gx, gy, gz⟩
      exact ⟨f.trans g, (congrArg g fx).trans gx, (congrArg g fy).trans gy,
        (congrArg g fz).trans gz⟩

/-- No external validity premise is needed for uniqueness. -/
theorem unique_isometry {d : Data} {t u : Triangle} (ht : t.Realizes d) (hu : u.Realizes d) :
    ∃! f : Plane ≃ᵢ Plane, f t.x = u.x ∧ f t.y = u.y ∧ f t.z = u.z :=
  unique_isometry_of_sides t u (ht.c.symm ▸ (valid_of_realizes ht).hc)
    (ht.a.trans hu.a.symm) (ht.b.trans hu.b.symm) (ht.c.trans hu.c.symm) hu.nd

/-- A class represents d if it contains a representative with all six measurements. -/
def Data.RepresentedBy (d : Data) (q : Quotient congruence) : Prop :=
  ∃ t : Triangle, t.Realizes d ∧ Quotient.mk congruence t = q

theorem unique_class_iff (d : Data) :
    (∃! q : Quotient congruence, d.RepresentedBy q) ↔ d.Realizable := by
  constructor
  · rintro ⟨_, ⟨t, ht, _⟩, _⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    refine ⟨Quotient.mk congruence t, ⟨t, ht, rfl⟩, ?_⟩
    rintro q ⟨u, hu, rfl⟩
    apply Quotient.sound
    exact (unique_isometry hu ht).exists

/-- A literal uniqueness theorem for the quotient, for the single symmetric test. -/
theorem quad_iff_unique_class (d : Data) :
    (d.Valid ∧ d.Sum ∧ d.Quad) ↔ ∃! q : Quotient congruence, d.RepresentedBy q := by
  rw [unique_class_iff, realizable_iff_valid_second]
  exact ⟨fun ⟨h, q⟩ => ⟨h, (second_iff_quad d h).mpr q⟩,
    fun ⟨h, m⟩ => ⟨h, (second_iff_quad d h).mp m⟩⟩

private theorem strict_side {a b c A : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hA : 0 < A) (hAπ : A < π)
    (e : a ^ 2 = b ^ 2 + c ^ 2 - 2 * b * c * cos A) : a < b + c := by
  have hm := strictAntiOn_cos ⟨hA.le, hAπ.le⟩ ⟨pi_pos.le, le_rfl⟩ hAπ
  rw [cos_pi] at hm
  apply (sq_lt_sq₀ ha.le (add_pos hb hc).le).mp
  linarith only [e, mul_pos (mul_pos hb hc) (show 0 < cos A + 1 by linarith only [hm])]

/-- All strict triangle inequalities are consequences of the equations. -/
theorem strict_inequalities (d : Data) (h : d.Valid) (s : d.Second) :
    d.a < d.b + d.c ∧ d.b < d.c + d.a ∧ d.c < d.a + d.b :=
  ⟨strict_side h.ha h.hb h.hc h.hA h.hAπ s.1,
   strict_side h.hb h.hc h.ha h.hB h.hBπ s.2.1,
   strict_side h.hc h.ha h.hb h.hC h.hCπ s.2.2⟩

/-- The sixth test contains no angle sum. The weak inequalities suffice. -/
theorem second_iff_sine_quad_weak (d : Data) (h : d.Valid) :
    d.Second ↔ d.Sine ∧ d.Quad ∧ d.WeakTriangle := by
  constructor
  · intro m
    obtain ⟨ha, hb, hc⟩ := strict_inequalities d h m
    exact ⟨((second_iff_sine d h).mp m).2, ((second_iff_quad d h).mp m).2, ha.le, hb.le, hc.le⟩
  · rintro ⟨s, q, w⟩
    exact second_of_sine_quad_weak d h s q w

/-- Under the two scalar tests, the Euclidean angle sum is equivalent to the
three weak inequalities on the sides. -/
theorem sum_iff_weak (d : Data) (h : d.Valid) (s : d.Sine) (q : d.Quad) :
    d.Sum ↔ d.WeakTriangle := by
  constructor
  · intro e
    have m := (second_iff_sine d h).mpr ⟨e, s⟩
    exact ((second_iff_sine_quad_weak d h).mp m).2.2
  · intro w
    exact ((second_iff_sine d h).mp (second_of_sine_quad_weak d h s q w)).1

/-- In particular, the inputs cannot stay on the degenerate boundary. -/
theorem strict_of_sine_quad_weak (d : Data) (h : d.Valid) (s : d.Sine) (q : d.Quad)
    (w : d.WeakTriangle) : d.a < d.b + d.c ∧ d.b < d.c + d.a ∧ d.c < d.a + d.b :=
  strict_inequalities d h (second_of_sine_quad_weak d h s q w)

/-- A characterization by a unique congruence class with all domain checks explicit. -/
theorem sine_quad_weak_iff_unique_class (d : Data) :
    (d.Valid ∧ d.Sine ∧ d.Quad ∧ d.WeakTriangle) ↔
      ∃! q : Quotient congruence, d.RepresentedBy q := by
  rw [unique_class_iff, realizable_iff_valid_second]
  exact ⟨fun ⟨h, e⟩ => ⟨h, (second_iff_sine_quad_weak d h).mpr e⟩,
    fun ⟨h, m⟩ => ⟨h, (second_iff_sine_quad_weak d h).mp m⟩⟩

/-- Six tests. Only the second and fifth explicitly require the angle sum. -/
theorem characterization (d : Data) (h : d.Valid) :
    List.TFAE [d.Realizable, d.Sum ∧ d.Sine, d.First, d.Second, d.Sum ∧ d.Quad,
      d.Sine ∧ d.Quad ∧ d.WeakTriangle] := by
  have e := second_iff_sine d h
  have f := first_iff_second d h
  have q := second_iff_quad d h
  simp only [List.tfae_cons_cons]
  exact ⟨(realizable_iff_second d h).trans e, e.symm.trans f.symm, f, q,
    q.symm.trans (second_iff_sine_quad_weak d h), List.tfae_singleton _⟩

/-- The point-level statement uses the usual metric, Mathlib noncollinearity
and the undirected angle of three points. -/
def Matches (a b c A B C : ℝ) (x y z : ℂ) : Prop :=
  ¬ Collinear ℝ ({x, y, z} : Set ℂ) ∧
  dist y z = a ∧ dist z x = b ∧ dist x y = c ∧
  ∠ y x z = A ∧ ∠ z y x = B ∧ ∠ x z y = C

theorem matches_iff (a b c A B C : ℝ) (x y z : ℂ) :
    Matches a b c A B C x y z ↔ (Triangle.mk x y z).Realizes ⟨a, b, c, A, B, C⟩ := by
  have e := nondegenerate_iff (Triangle.mk x y z)
  exact ⟨fun ⟨n, i, j, k, u, v, w⟩ => ⟨e.mpr n, i, j, k, u, v, w⟩,
    fun r => ⟨e.mp r.nd, r.a, r.b, r.c, r.A, r.B, r.C⟩⟩

/-- Fully expanded numerical characterization, and uniqueness of the whole-plane
isometry relating any two ordered realizations of the same six real numbers. -/
theorem full (a b c A B C : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hAπ : A < π) (hBπ : B < π) (hCπ : C < π) :
    List.TFAE [
      ∃ x y z : ℂ, Matches a b c A B C x y z,
      A + B + C = π ∧ a / sin A = b / sin B ∧ b / sin B = c / sin C,
      a = b * cos C + c * cos B ∧ b = c * cos A + a * cos C ∧ c = a * cos B + b * cos A,
      a ^ 2 = b ^ 2 + c ^ 2 - 2 * b * c * cos A ∧
        b ^ 2 = c ^ 2 + a ^ 2 - 2 * c * a * cos B ∧
        c ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b * cos C,
      A + B + C = π ∧
        a ^ 2 + b ^ 2 + c ^ 2 = 2 * (b * c * cos A + c * a * cos B + a * b * cos C),
      (a / sin A = b / sin B ∧ b / sin B = c / sin C) ∧
        a ^ 2 + b ^ 2 + c ^ 2 = 2 * (b * c * cos A + c * a * cos B + a * b * cos C) ∧
        a ≤ b + c ∧ b ≤ c + a ∧ c ≤ a + b] ∧
    (∀ x y z x' y' z' : ℂ, Matches a b c A B C x y z → Matches a b c A B C x' y' z' →
      ∃! f : ℂ ≃ᵢ ℂ, f x = x' ∧ f y = y' ∧ f z = z') := by
  let d : Data := ⟨a, b, c, A, B, C⟩
  have hv : d.Valid := ⟨ha, hb, hc, hA, hB, hC, hAπ, hBπ, hCπ⟩
  have eq : (∃ x y z : ℂ, Matches a b c A B C x y z) ↔ d.Realizable := by
    constructor
    · rintro ⟨x, y, z, h⟩
      exact ⟨⟨x, y, z⟩, (matches_iff ..).mp h⟩
    · rintro ⟨⟨x, y, z⟩, h⟩
      exact ⟨x, y, z, (matches_iff ..).mpr h⟩
  constructor
  · rw [eq]
    exact characterization d hv
  · intro x y z x' y' z' h h'
    exact unique_isometry ((matches_iff ..).mp h) ((matches_iff ..).mp h')

/-- The executable integer predicate also decides unique realizability in
the original quotient by labelled whole-plane isometry. -/
theorem Exact.checkInt_unique_class (a b c p q r : ℚ) :
    Exact.checkInt a b c p q r = true ↔
      ∃! q' : Quotient congruence, (Exact.arccosData a b c p q r).RepresentedBy q' :=
  (Exact.checkInt_realizable a b c p q r).trans (unique_class_iff _).symm

end TriangleData
