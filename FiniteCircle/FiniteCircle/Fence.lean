import Mathlib.Tactic
import Mathlib.Order.Hom.Basic
import Mathlib.Topology.Homotopy.Basic

namespace FiniteCircle

variable {A B C D : Type*} [PartialOrder A] [PartialOrder B] [PartialOrder C] [PartialOrder D]

/-- Finite zig-zags of pointwise comparisons between monotone maps. -/
def Fence (f g : A →o B) : Prop := Relation.EqvGen (fun f g : A →o B => f ≤ g) f g

theorem Fence.refl (f : A →o B) : Fence f f := Relation.EqvGen.refl f
theorem Fence.symm {f g : A →o B} (h : Fence f g) : Fence g f := Relation.EqvGen.symm _ _ h
theorem Fence.trans {f g h : A →o B} (hf : Fence f g) (hg : Fence g h) : Fence f h :=
  Relation.EqvGen.trans _ _ _ hf hg
theorem Fence.of_le {f g : A →o B} (h : f ≤ g) : Fence f g := Relation.EqvGen.rel _ _ h

theorem Fence.compLeft {f g : A →o B} (h : Fence f g) (u : B →o C) :
    Fence (u.comp f) (u.comp g) := by
  induction h with
  | rel _ _ h => exact Fence.of_le (fun x => u.monotone (h x))
  | refl => exact Fence.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem Fence.compRight {f g : A →o B} (h : Fence f g) (u : C →o A) :
    Fence (f.comp u) (g.comp u) := by
  induction h with
  | rel _ _ h => exact Fence.of_le (fun x => h (u x))
  | refl => exact Fence.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

def fenceSetoid (A B : Type*) [PartialOrder A] [PartialOrder B] : Setoid (A →o B) where
  r := Fence
  iseqv := ⟨Fence.refl, Fence.symm, Fence.trans⟩

def Classes (A B : Type*) [PartialOrder A] [PartialOrder B] := Quotient (fenceSetoid A B)

structure CoreEquiv (A B : Type*) [PartialOrder A] [PartialOrder B] where
  toCore : A →o B
  fromCore : B →o A
  left : Fence (fromCore.comp toCore) (OrderHom.id)
  right : Fence (toCore.comp fromCore) (OrderHom.id)

/-- Classification does not depend on removable points in either space. -/
def classesEquiv (e : CoreEquiv A B) (e' : CoreEquiv C D) : Classes A C ≃ Classes B D where
  toFun := Quotient.map (fun f => e'.toCore.comp (f.comp e.fromCore))
    (fun _ _ h => (h.compRight e.fromCore).compLeft e'.toCore)
  invFun := Quotient.map (fun f => e'.fromCore.comp (f.comp e.toCore))
    (fun _ _ h => (h.compRight e.toCore).compLeft e'.fromCore)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ f =>
      apply Quotient.sound
      change Fence (e'.fromCore.comp ( (e'.toCore.comp (f.comp e.fromCore)).comp e.toCore)) f
      have h₁ := (e.left.compLeft f).compLeft (e'.fromCore.comp e'.toCore)
      have h₂ := e'.left.compRight f
      exact h₁.trans h₂
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ f =>
      apply Quotient.sound
      change Fence (e'.toCore.comp ( (e'.fromCore.comp (f.comp e.toCore)).comp e.fromCore)) f
      have h₁ := (e.right.compLeft f).compLeft (e'.toCore.comp e'.fromCore)
      have h₂ := e'.right.compRight f
      exact h₁.trans h₂

noncomputable def beatUp (a b : A) (hab : a < b) (least : ∀ x, a < x → b ≤ x) :
    CoreEquiv A {x : A // x ≠ a} := by
  classical
  let r : A → {x : A // x ≠ a} := fun x => if h : x = a then ⟨b,ne_of_gt hab⟩ else ⟨x,h⟩
  have hr : Monotone r := by
    intro x y hxy
    by_cases hx : x = a <;> by_cases hy : y = a
    · simp [r,hx,hy]
    · simp [r,hx,hy]
      exact least y (lt_of_le_of_ne (hx ▸ hxy) (Ne.symm hy))
    · simp [r,hx,hy]
      exact le_trans (hy ▸ hxy) hab.le
    · simpa [r,hx,hy] using hxy
  let i : {x : A // x ≠ a} →o A := ⟨Subtype.val,fun _ _ h => h⟩
  let re : A →o {x : A // x ≠ a} := ⟨r,hr⟩
  refine ⟨re,i, (Fence.of_le ?_).symm, Fence.of_le ?_⟩
  · intro x
    change x ≤ (r x).val
    by_cases h : x=a
    · simpa [r,h] using hab.le
    · simp [r,h]
  · intro x
    change r x.val ≤ x
    simp [r,x.property]

noncomputable def beatDown (a b : A) (hba : b < a) (greatest : ∀ x, x < a → x ≤ b) :
    CoreEquiv A {x : A // x ≠ a} := by
  classical
  let r : A → {x : A // x ≠ a} := fun x => if h : x = a then ⟨b,ne_of_lt hba⟩ else ⟨x,h⟩
  have hr : Monotone r := by
    intro x y hxy
    by_cases hx : x = a <;> by_cases hy : y = a
    · simp [r,hx,hy]
    · simp [r,hx,hy]
      exact le_trans hba.le (hx ▸ hxy)
    · simp [r,hx,hy]
      exact greatest x (lt_of_le_of_ne (hy ▸ hxy) hx)
    · simpa [r,hx,hy] using hxy
  let i : {x : A // x ≠ a} →o A := ⟨Subtype.val,fun _ _ h => h⟩
  let re : A →o {x : A // x ≠ a} := ⟨r,hr⟩
  refine ⟨re,i, Fence.of_le ?_, Fence.of_le ?_⟩
  · intro x
    change (r x).val ≤ x
    by_cases h : x=a
    · simpa [r,h] using hba.le
    · simp [r,h]
  · intro x
    change r x.val ≤ x
    simp [r,x.property]

def CoreEquiv.trans (e : CoreEquiv A B) (f : CoreEquiv B C) : CoreEquiv A C where
  toCore := f.toCore.comp e.toCore
  fromCore := e.fromCore.comp f.fromCore
  left := ((f.left.compRight e.toCore).compLeft e.fromCore).trans e.left
  right := ((e.right.compRight f.fromCore).compLeft f.toCore).trans f.right

end FiniteCircle
