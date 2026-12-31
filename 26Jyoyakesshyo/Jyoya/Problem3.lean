import Jyoya.ThreeGeometry
import Jyoya.ThreeCenters

/-!
# 3. The angle at the foot of the perpendicular

`Jyoya.Problem3.full` assumes only noncollinearity and AB < AC in a Euclidean plane.
`Given` specifies the two circles and six points without assuming uniqueness,
the position of Y on the line BC, or the target equality.
-/
noncomputable section
namespace Jyoya.Problem3.Audit
open EuclideanGeometry Affine Real
open scoped RealInnerProductSpace
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]

structure Drawing (P : Type*) [MetricSpace P] where
  inc : Sphere P
  circ : Sphere P
  I : P
  D : P
  X : P
  M : P
  Y : P
  H : P

/-- Only the construction data as given, with line and circle incidence.
All three sides of the triangle are indexed by their opposite vertices. -/
def Given (T : Triangle ℝ P) (d : Drawing P) : Prop :=
  (d.inc.center ∈ T.interior ∧ ∀ i, d.inc.IsTangent (sideLine T i)) ∧
  (∀ i, T.points i ∈ d.circ) ∧ d.I = d.inc.center ∧
  (d.D ∈ d.inc ∧ Wbtw ℝ (T.points 1) d.D (T.points 2)) ∧
  (d.X ∈ d.circ ∧ d.X ∈ line[ℝ,T.points 0,d.D] ∧ d.X ≠ T.points 0) ∧
  (d.M ∈ d.circ ∧ d.M ∈ line[ℝ,T.points 0,d.I] ∧ d.M ≠ T.points 0) ∧
  (d.Y ∈ line[ℝ,d.M,d.X] ∧ d.Y ∈ line[ℝ,T.points 1,T.points 2]) ∧
  (d.H ∈ line[ℝ,d.I,d.Y] ∧ ⟪T.points 0 -ᵥ d.H, d.Y -ᵥ d.I⟫ = 0)

def Canonical (T : Triangle ℝ P) (d : Drawing P) : Prop :=
  d.inc = T.insphere ∧ d.circ = T.circumsphere ∧ d.I = T.incenter ∧
  d.D = T.touchpoint ∅ 0 ∧ Second T (T.touchpoint ∅ 0) d.X ∧
  Second T T.incenter d.M ∧ Cross T d.X d.M d.Y ∧ Foot T d.Y d.H

variable [Fact (Module.finrank ℝ V = 2)]

theorem normalize (T : Triangle ℝ P) (d : Drawing P) : Given T d ↔ Canonical T d := by
  unfold Given Canonical
  rw [incircle_iff T, circumcircle_iff T]
  refine and_congr_right fun hi => and_congr_right fun ho => ?_
  rw [hi, ho, T.insphere_center, (contact T).2]
  refine and_congr_right fun hI => and_congr_right fun hD => ?_
  rw [hI, hD]
  rfl

/-- Uniqueness is for the construction predicate alone, independently of the desired result. -/
theorem drawing_unique (T : Triangle ℝ P)
    (hlt : dist (T.points 0) (T.points 1) < dist (T.points 0) (T.points 2)) :
    ∃! d, Given T d := by
  obtain ⟨hX, hM, hY⟩ := (construction T hlt).1
  obtain ⟨X,hx,ux⟩ := hX
  obtain ⟨M,hm,um⟩ := hM
  obtain ⟨Y,hy,uy⟩ := (hY X M hx hm).2.1
  obtain ⟨H,hh,uh⟩ := foot_unique T Y
  refine ⟨⟨T.insphere,T.circumsphere,T.incenter,T.touchpoint ∅ 0,X,M,Y,H⟩,
    (normalize T _).mpr ⟨rfl,rfl,rfl,rfl,hx,hm,hy,hh⟩, ?_⟩
  rintro ⟨inc,circ,i,d,x,m,y,h⟩ hgiven
  obtain ⟨hi,ho,hei,hed,hx',hm',hy',hh'⟩ := (normalize T _).mp hgiven
  change inc = T.insphere at hi
  change circ = T.circumsphere at ho
  change i = T.incenter at hei
  change d = T.touchpoint ∅ 0 at hed
  have hxe : x = X := ux x hx'
  have hme : m = M := um m hm'
  subst x m
  have hye : y = Y := uy y hy'
  subst y
  have hhe : h = H := uh h hh'
  subst inc circ i d h
  rfl

/-- The endpoints of every defining line and all rays used in the angles
are distinct where needed. The final angles are strictly obtuse. -/
def Result (A B C : P) (d : Drawing P) : Prop :=
  Sbtw ℝ B d.D C ∧ Sbtw ℝ d.Y B C ∧ ¬ Wbtw ℝ B d.Y C ∧
  A ≠ d.D ∧ A ≠ d.I ∧ d.I ≠ d.D ∧ d.X ≠ d.M ∧ d.I ≠ d.Y ∧
  A ≠ d.H ∧ d.H ≠ d.D ∧
  π / 2 < ∠ A d.H d.D ∧ ∠ A d.H d.D < π ∧ ∠ A d.H d.D = ∠ A d.I d.D

theorem all_drawings (T : Triangle ℝ P)
    (hlt : dist (T.points 0) (T.points 1) < dist (T.points 0) (T.points 2))
    (d : Drawing P) (hd : Given T d) :
    Result (T.points 0) (T.points 1) (T.points 2) d := by
  obtain ⟨_,_,hi,ht,hx,hm,hy,hh⟩ := (normalize T d).mp hd
  obtain ⟨hne, _, hc⟩ := (construction T hlt).1.2.2 _ _ hx hm
  obtain ⟨hyi,_,hpos⟩ := hc _ hy
  obtain ⟨hna,hnd,ho,hpi,he⟩ := conclusion T hlt hx hm hy hh
  have hdist : 0 < dist T.incenter (T.touchpoint ∅ 0) := by
    rw [T.dist_incenter]
    exact T.inradius_pos
  unfold Result
  rw [hi,ht]
  exact ⟨(contact T).1, hpos, hpos.not_swap_left,
    (T.touchpoint_empty_ne_point 0 0).symm, (T.incenter_ne_point 0).symm, dist_pos.mp hdist,
    hne, hyi.symm, hna.symm, hnd, ho, hpi, he⟩

/-- Reading BC as the closed segment in the definition of Y would be impossible. -/
theorem no_segment_intersection (T : Triangle ℝ P)
    (hlt : dist (T.points 0) (T.points 1) < dist (T.points 0) (T.points 2))
    {X M : P} (hx : Second T (T.touchpoint ∅ 0) X) (hm : Second T T.incenter M) :
    ¬ ∃ Y, Y ∈ line[ℝ,M,X] ∧ Wbtw ℝ (T.points 1) Y (T.points 2) := by
  rintro ⟨Y,hY,hb⟩
  have h := (construction T hlt).1.2.2 X M hx hm
  exact (h.2.2 Y ⟨hY,hb.mem_affineSpan⟩).2.2.not_swap_left hb

end Jyoya.Problem3.Audit

namespace Jyoya.Problem3
open Audit Affine
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]

/-- From three ordinary noncollinear points and the single side inequality:
the unique construction exists, and every admissible construction works. -/
theorem full (A B C : P) (hn : ¬ Collinear ℝ ({A,B,C} : Set P)) (hlt : dist A B < dist A C) :
    let T : Triangle ℝ P := ⟨![A,B,C], affineIndependent_iff_not_collinear_set.mpr hn⟩
    (∃! d, Given T d) ∧ (∀ d, Given T d → Result A B C d) := by
  let T : Triangle ℝ P := ⟨![A,B,C], affineIndependent_iff_not_collinear_set.mpr hn⟩
  exact ⟨drawing_unique T hlt, all_drawings T hlt⟩

/-- Compatibility with the name used in the separate semantic audit. -/
theorem Audit.full (A B C : P) (hn : ¬ Collinear ℝ ({A,B,C} : Set P)) (hlt : dist A B < dist A C) :
    let T : Triangle ℝ P := ⟨![A,B,C], affineIndependent_iff_not_collinear_set.mpr hn⟩
    (∃! d, Given T d) ∧ (∀ d, Given T d → Result A B C d) :=
  Jyoya.Problem3.full A B C hn hlt

end Jyoya.Problem3
