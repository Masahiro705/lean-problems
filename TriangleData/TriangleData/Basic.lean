module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! Independent numerical input and the geometry it is intended to encode. -/
@[expose] public section
noncomputable section
namespace TriangleData
open Real
open scoped EuclideanGeometry

/-- The six entries are independent. Angles are measured in radians. -/
structure Data where
  a : ℝ
  b : ℝ
  c : ℝ
  A : ℝ
  B : ℝ
  C : ℝ

/-- In particular, no angle sum or triangle inequalities are assumed. -/
structure Data.Valid (d : Data) : Prop where
  ha : 0 < d.a
  hb : 0 < d.b
  hc : 0 < d.c
  hA : 0 < d.A
  hB : 0 < d.B
  hC : 0 < d.C
  hAπ : d.A < π
  hBπ : d.B < π
  hCπ : d.C < π

def Data.Sum (d : Data) : Prop := d.A + d.B + d.C = π

def Data.Sine (d : Data) : Prop :=
  d.a / sin d.A = d.b / sin d.B ∧ d.b / sin d.B = d.c / sin d.C

def Data.First (d : Data) : Prop :=
  d.a = d.b * cos d.C + d.c * cos d.B ∧
  d.b = d.c * cos d.A + d.a * cos d.C ∧
  d.c = d.a * cos d.B + d.b * cos d.A

def Data.Second (d : Data) : Prop :=
  d.a ^ 2 = d.b ^ 2 + d.c ^ 2 - 2 * d.b * d.c * cos d.A ∧
  d.b ^ 2 = d.c ^ 2 + d.a ^ 2 - 2 * d.c * d.a * cos d.B ∧
  d.c ^ 2 = d.a ^ 2 + d.b ^ 2 - 2 * d.a * d.b * cos d.C

def Data.Quad (d : Data) : Prop :=
  d.a ^ 2 + d.b ^ 2 + d.c ^ 2 =
    2 * (d.b * d.c * cos d.A + d.c * d.a * cos d.B + d.a * d.b * cos d.C)

/-- The three weak triangle inequalities. Equality is allowed in the input. -/
def Data.WeakTriangle (d : Data) : Prop :=
  d.a ≤ d.b + d.c ∧ d.b ≤ d.c + d.a ∧ d.c ≤ d.a + d.b

/-- The complex plane with its usual real Euclidean inner product and metric. -/
abbrev Plane := ℂ

/-- Ordered vertices. Degeneracy is ruled out in the realization predicate. -/
structure Triangle where
  x : Plane
  y : Plane
  z : Plane

/-- The oriented double area is nonzero, with either orientation allowed. -/
def Triangle.Nondegenerate (t : Triangle) : Prop :=
  (t.y.re - t.x.re) * (t.z.im - t.x.im) - (t.y.im - t.x.im) * (t.z.re - t.x.re) ≠ 0

/-- Congruences extend to bijective isometries of the entire plane. -/
def Triangle.Congruent (t u : Triangle) : Prop :=
  ∃ f : Plane ≃ᵢ Plane, f t.x = u.x ∧ f t.y = u.y ∧ f t.z = u.z

/-- Each side is opposite the vertex at which its corresponding angle is taken. -/
structure Triangle.Realizes (t : Triangle) (d : Data) : Prop where
  nd : t.Nondegenerate
  a : dist t.y t.z = d.a
  b : dist t.z t.x = d.b
  c : dist t.x t.y = d.c
  A : ∠ t.y t.x t.z = d.A
  B : ∠ t.z t.y t.x = d.B
  C : ∠ t.x t.z t.y = d.C

def Data.Realizable (d : Data) : Prop := ∃ t : Triangle, t.Realizes d

end TriangleData
