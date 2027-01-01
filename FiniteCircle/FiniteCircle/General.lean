import FiniteCircle.Cardinality
import Mathlib.Topology.Specialization

namespace FiniteCircle

/-- Classes of honest continuous maps modulo Mathlib's topological homotopy. -/
def topSetoid (A B : Type*) [TopologicalSpace A] [TopologicalSpace B] : Setoid C(A,B) where
  r := ContinuousMap.Homotopic
  iseqv := ContinuousMap.Homotopic.equivalence

def TopClasses (A B : Type*) [TopologicalSpace A] [TopologicalSpace B] :=
  Quotient (topSetoid A B)

variable {A B C D : Type*} [PartialOrder A] [PartialOrder B] [PartialOrder C] [PartialOrder D]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
  [Topology.IsUpperSet A] [Topology.IsUpperSet B] [Topology.IsUpperSet C] [Topology.IsUpperSet D]

def topClassesEquiv [Finite A] : Classes A B ≃ TopClasses A B where
  toFun := Quotient.map asContinuous (fun _ _ h => Fence.homotopic h)
  invFun := Quotient.map asOrder (fun f g h => by
    apply fence_of_homotopic
    exact h)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ f => rfl
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ f => rfl

/-- Transfer to any finite upper-set space with the specified homotopy core.
Both source and target can have an arbitrary number of removable points. -/
def topCoreEquiv [Finite A] [Finite B] (e : CoreEquiv A B) (e' : CoreEquiv C D) :
    TopClasses A C ≃ TopClasses B D :=
  topClassesEquiv.symm.trans ((classesEquiv e e').trans topClassesEquiv)

theorem general_count [Finite A] {m n : ℤ} (hm : 2≤m) (hn : 2≤n)
    (e : CoreEquiv A (Crown (2*m))) (e' : CoreEquiv C (Crown (2*n))) :
    Nat.card (TopClasses A C) =
      if n ∣ m then (2*(m/n)-1+2*n).toNat else (2*(m/n)+1).toNat := by
  rw [Nat.card_congr (topCoreEquiv e e'),← Nat.card_congr (topClassesEquiv (A:=Crown (2*m)) (B:=Crown (2*n)))]
  exact class_count_closed m n hm hn

/-- Attach a new lower beat point below p, without adding any other
comparabilities among the original vertices. -/
inductive Added (A : Type*) (p : A)
  | old : A → Added A p
  | tip : Added A p

namespace Added
variable {A : Type*} [PartialOrder A] {p : A}

def rel : Added A p → Added A p → Prop
  | old a,old b => a≤b
  | tip,old b => p≤b
  | old _,tip => False
  | tip,tip => True

instance : PartialOrder (Added A p) where
  le := rel
  le_refl a := by cases a <;> simp [rel]
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp [rel] at * <;> first | exact le_trans hab hbc | assumption | trivial
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp [rel] at * <;> exact le_antisymm hab hba

def optionEquiv : Added A p ≃ Option A where
  toFun | old a => some a | tip => none
  invFun | some a => old a | none => tip
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl

instance [Finite A] : Finite (Added A p) := Finite.of_injective optionEquiv optionEquiv.injective
instance : TopologicalSpace (Added A p) := Topology.upperSet _
instance : Topology.IsUpperSet (Added A p) := ⟨rfl⟩

def collapse : Added A p →o A where
  toFun | old a => a | tip => p
  monotone' := by
    intro a b h
    change rel a b at h
    cases a <;> cases b <;> simp [rel] at h ⊢ <;> assumption

def embed : A →o Added A p := ⟨old,fun _ _ h => h⟩

def core : CoreEquiv (Added A p) A where
  toCore := collapse
  fromCore := embed
  left := (Fence.of_le (by
    intro a
    cases a with
    | old a => change old a ≤ old a; exact le_rfl
    | tip => change rel tip (old p); exact le_rfl)).symm
  right := Fence.refl _

theorem card [Finite A] : Nat.card (Added A p)=Nat.card A+1 := by
  rw [Nat.card_congr (optionEquiv (A:=A) (p:=p))]
  letI := Fintype.ofFinite A
  simp [Nat.card_eq_fintype_card]

end Added

/-- Explicit five-point and seven-point spaces, not merely numerical tests. -/
def fivePoint := Added (Crown 4) (res 4 (by norm_num) 0)
def sevenPoint := Added (Crown 6) (res 6 (by norm_num) 0)

instance : PartialOrder fivePoint := by unfold fivePoint; infer_instance
instance : Finite fivePoint := by unfold fivePoint; infer_instance
instance : TopologicalSpace fivePoint := Topology.upperSet _
instance : Topology.IsUpperSet fivePoint := ⟨rfl⟩
instance : PartialOrder sevenPoint := by unfold sevenPoint; infer_instance
instance : Finite sevenPoint := by unfold sevenPoint; infer_instance
instance : TopologicalSpace sevenPoint := Topology.upperSet _
instance : Topology.IsUpperSet sevenPoint := ⟨rfl⟩

theorem crown_card (L : ℤ) (hL : 0<L) : Nat.card (Crown L)=L.toNat := by
  let e : Crown L ≃ Fin L.toNat :=
    ⟨fun a => ⟨a.val.toNat,by have := a.nonneg; have := a.lt_len; omega⟩,
      fun k => ⟨k.val,by omega,by have := k.isLt; omega⟩,
      fun a => Crown.ext' (Int.toNat_of_nonneg a.nonneg),
      fun k => Fin.ext (by simp)⟩
  rw [Nat.card_congr e,Nat.card_fin]

theorem five_card : Nat.card fivePoint=5 := by
  unfold fivePoint; rw [Added.card,crown_card 4 (by norm_num)]; norm_num

theorem seven_card : Nat.card sevenPoint=7 := by
  unfold sevenPoint; rw [Added.card,crown_card 6 (by norm_num)]; norm_num

def CoreEquiv.refl (X : Type*) [PartialOrder X] : CoreEquiv X X :=
  ⟨OrderHom.id,OrderHom.id,Fence.refl _,Fence.refl _⟩

theorem five_to_four : Nat.card (TopClasses fivePoint (Crown 4))=5 := by
  have h := general_count (m:=2) (n:=2) (by norm_num) (by norm_num)
    (Added.core (A:=Crown 4) (p:=res 4 (by norm_num) 0)) (CoreEquiv.refl (Crown 4))
  norm_num at h
  exact h

theorem seven_to_four : Nat.card (TopClasses sevenPoint (Crown 4))=3 := by
  have h := general_count (m:=3) (n:=2) (by norm_num) (by norm_num)
    (Added.core (A:=Crown 6) (p:=res 6 (by norm_num) 0)) (CoreEquiv.refl (Crown 4))
  norm_num at h
  exact h

end FiniteCircle
