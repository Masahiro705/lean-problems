import FiniteCircle.Spaces
import Mathlib.CategoryTheory.Category.Basic

namespace FiniteCircle

variable {W X Y Z : Type*} [TopologicalSpace W] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z]

def topId (X : Type*) [TopologicalSpace X] : TopClasses X X :=
  Quotient.mk (topSetoid X X) (ContinuousMap.id X)

/-- Function order. Thus the product g * f of endomorphisms acts by g after f. -/
def topComp (g : TopClasses Y Z) (f : TopClasses X Y) : TopClasses X Z :=
  Quotient.liftOn₂ g f (fun b a => Quotient.mk (topSetoid X Z) (b.comp a))
    (fun _ _ _ _ hb ha => Quotient.sound (ContinuousMap.Homotopic.comp hb ha))

theorem topComp_assoc (h : TopClasses Y Z) (g : TopClasses X Y) (f : TopClasses W X) :
    topComp (topComp h g) f = topComp h (topComp g f) := by
  induction h using Quotient.inductionOn
  induction g using Quotient.inductionOn
  induction f using Quotient.inductionOn
  rfl

theorem topId_comp (f : TopClasses X Y) : topComp (topId Y) f = f := by
  induction f using Quotient.inductionOn
  rfl

theorem topComp_id (f : TopClasses X Y) : topComp f (topId X) = f := by
  induction f using Quotient.inductionOn
  rfl

instance (X : Type*) [TopologicalSpace X] : Monoid (TopClasses X X) where
  one := topId X
  mul := topComp
  one_mul := topId_comp
  mul_one := topComp_id
  mul_assoc := topComp_assoc

variable {X' Y' Z' : Type*} [TopologicalSpace X'] [TopologicalSpace Y'] [TopologicalSpace Z']

theorem topCore_id (e : TopCoreEquiv X X') :
    topCoreClasses e e (topId X) = topId X' := Quotient.sound e.right

/-- The two copies of the intermediate equivalence cancel up to homotopy. -/
theorem topCore_comp (e : TopCoreEquiv X X') (d : TopCoreEquiv Y Y')
    (c : TopCoreEquiv Z Z') (g : TopClasses Y Z) (f : TopClasses X Y) :
    topCoreClasses e c (topComp g f) =
      topComp (topCoreClasses d c g) (topCoreClasses e d f) := by
  induction g using Quotient.inductionOn with
  | _ b =>
    induction f using Quotient.inductionOn with
    | _ a =>
      apply Quotient.sound
      exact (ContinuousMap.Homotopic.refl (c.toCore.comp b)).comp
        (d.left.symm.comp (ContinuousMap.Homotopic.refl (a.comp e.fromCore)))

def topCoreEnd (e : TopCoreEquiv X X') : TopClasses X X ≃* TopClasses X' X' where
  toEquiv := topCoreClasses e e
  map_mul' := topCore_comp e e e

/-- The parameter is half the cardinality of the minimal model. -/
structure Circle where
  m : ℕ
  large : 2 ≤ m

namespace Circle
def len (A : Circle) : ℤ := 2 * (A.m : ℤ)
theorem bound (A : Circle) : 4 ≤ A.len := by unfold len; have := A.large; omega
theorem pos (A : Circle) : 0 < A.len := by have := A.bound; omega
theorem even (A : Circle) : A.len % 2 = 0 := by unfold len; omega
abbrev space (A : Circle) := Crown A.len
abbrev Code (A B : Circle) := Codes A.len B.len
end Circle

/-- Models include all finite circles with a chosen crown homotopy equivalence,
and may even be infinite. The hom type uses the original spaces. -/
structure CircleModel where
  carrier : Type
  [top : TopologicalSpace carrier]
  core : Circle
  comparison : TopCoreEquiv carrier core.space

attribute [instance] CircleModel.top

instance : CategoryTheory.Category.{0} CircleModel where
  Hom X Y := TopClasses X.carrier Y.carrier
  id X := topId X.carrier
  comp f g := topComp g f
  id_comp := topComp_id
  comp_id := topId_comp
  assoc f g h := (topComp_assoc h g f).symm

def Circle.model (A : Circle) : CircleModel where
  carrier := A.space
  core := A
  comparison := ⟨ContinuousMap.id _, ContinuousMap.id _,
    ContinuousMap.Homotopic.refl _, ContinuousMap.Homotopic.refl _⟩

end FiniteCircle
