import FiniteCircle.General

namespace FiniteCircle
open Topology

variable {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace X'] [TopologicalSpace Y']

/-- Homeomorphism invariance of the set of (ordinary, unbased) homotopy classes. -/
def topHomeoEquiv (e : X ≃ₜ X') (f : Y ≃ₜ Y') : TopClasses X Y ≃ TopClasses X' Y' where
  toFun := Quotient.map (fun g => f.toContinuousMap.comp (g.comp e.symm.toContinuousMap))
    (fun _ _ h => (ContinuousMap.Homotopic.refl _).comp (h.comp (ContinuousMap.Homotopic.refl _)))
  invFun := Quotient.map (fun g => f.symm.toContinuousMap.comp (g.comp e.toContinuousMap))
    (fun _ _ h => (ContinuousMap.Homotopic.refl _).comp (h.comp (ContinuousMap.Homotopic.refl _)))
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ g =>
      apply Quotient.sound
      have hh : f.symm.toContinuousMap.comp
          ((f.toContinuousMap.comp (g.comp e.symm.toContinuousMap)).comp e.toContinuousMap) = g := by
        ext x
        simp
      change ContinuousMap.Homotopic (f.symm.toContinuousMap.comp ((f.toContinuousMap.comp (g.comp e.symm.toContinuousMap)).comp e.toContinuousMap)) g
      rw [hh]
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ g =>
      apply Quotient.sound
      have hh : f.toContinuousMap.comp
          ((f.symm.toContinuousMap.comp (g.comp e.toContinuousMap)).comp e.symm.toContinuousMap) = g := by
        ext x
        simp
      change ContinuousMap.Homotopic (f.toContinuousMap.comp ((f.symm.toContinuousMap.comp (g.comp e.toContinuousMap)).comp e.symm.toContinuousMap)) g
      rw [hh]

local instance {A : Type*} [PartialOrder A] : PartialOrder (WithUpperSet A) := ‹PartialOrder A›

/-- Intrinsic formulation for finite T0 topological spaces: their
specialization posets carry precisely the upper-set topology via a homeomorphism.
The hypotheses say that their homotopy cores are crowns, not merely that their
order complexes or weak homotopy groups are those of a circle. -/
theorem finite_space_count [Finite X] [Finite Y] [T0Space X] [T0Space Y]
    {m n : ℤ} (hm : 2≤m) (hn : 2≤n)
    (e : CoreEquiv (WithUpperSet (Specialization X)) (Crown (2*m)))
    (f : CoreEquiv (WithUpperSet (Specialization Y)) (Crown (2*n))) :
    Nat.card (TopClasses X Y)=
      if n ∣ m then (2*(m/n)-1+2*n).toNat else (2*(m/n)+1).toNat := by
  let E := homeoWithUpperSetTopologyorderIso X
  let F := homeoWithUpperSetTopologyorderIso Y
  letI : Finite (WithUpperSet (Specialization X)) := Finite.of_injective E.symm E.symm.injective
  rw [Nat.card_congr (topHomeoEquiv E F)]
  exact general_count hm hn e f

/-- For arbitrary topological spaces (including non-T0 spaces), an actual
homotopy equivalence is sufficient. No finite or separation assumption is
needed for this transfer. -/
structure TopCoreEquiv (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  toCore : C(X,Y)
  fromCore : C(Y,X)
  left : (fromCore.comp toCore).Homotopic (ContinuousMap.id X)
  right : (toCore.comp fromCore).Homotopic (ContinuousMap.id Y)

def topCoreClasses (e : TopCoreEquiv X X') (f : TopCoreEquiv Y Y') :
    TopClasses X Y ≃ TopClasses X' Y' where
  toFun := Quotient.map (fun g => f.toCore.comp (g.comp e.fromCore))
    (fun _ _ h => (ContinuousMap.Homotopic.refl _).comp (h.comp (ContinuousMap.Homotopic.refl _)))
  invFun := Quotient.map (fun g => f.fromCore.comp (g.comp e.toCore))
    (fun _ _ h => (ContinuousMap.Homotopic.refl _).comp (h.comp (ContinuousMap.Homotopic.refl _)))
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ g =>
      apply Quotient.sound
      change ContinuousMap.Homotopic
        (f.fromCore.comp ((f.toCore.comp (g.comp e.fromCore)).comp e.toCore)) g
      let h₁ := (ContinuousMap.Homotopic.refl (f.fromCore.comp f.toCore)).comp
        ((ContinuousMap.Homotopic.refl g).comp e.left)
      exact h₁.trans (f.left.comp (ContinuousMap.Homotopic.refl g))
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ g =>
      apply Quotient.sound
      change ContinuousMap.Homotopic
        (f.toCore.comp ((f.fromCore.comp (g.comp e.toCore)).comp e.fromCore)) g
      let h₁ := (ContinuousMap.Homotopic.refl (f.toCore.comp f.fromCore)).comp
        ((ContinuousMap.Homotopic.refl g).comp e.right)
      exact h₁.trans (f.right.comp (ContinuousMap.Homotopic.refl g))

theorem any_space_count {m n : ℤ} (hm : 2≤m) (hn : 2≤n)
    (e : TopCoreEquiv X (Crown (2*m))) (f : TopCoreEquiv Y (Crown (2*n))) :
    Nat.card (TopClasses X Y)=
      if n ∣ m then (2*(m/n)-1+2*n).toNat else (2*(m/n)+1).toNat := by
  rw [Nat.card_congr (topCoreClasses e f),← Nat.card_congr (topClassesEquiv (A:=Crown (2*m)) (B:=Crown (2*n)))]
  exact class_count_closed m n hm hn

end FiniteCircle
