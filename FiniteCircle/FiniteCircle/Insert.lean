import FiniteCircle.Examples

namespace FiniteCircle

/-- Insert a point strictly between comparable endpoints. If the endpoints
are a covering pair this subdivides exactly that edge of the Hasse diagram. -/
inductive Inserted (A : Type*) [PartialOrder A] (a b : A) (h : a<b)
  | old : A → Inserted A a b h
  | middle : Inserted A a b h

namespace Inserted
variable {A : Type*} [PartialOrder A] {a b : A} {h : a<b}

def rel (x y : Inserted A a b h) : Prop := by
  cases x with
  | old x =>
    cases y with
    | old y => exact x≤y
    | middle => exact x≤a
  | middle =>
    cases y with
    | old y => exact b≤y
    | middle => exact True

instance : PartialOrder (Inserted A a b h) where
  le := rel
  le_refl x := by cases x <;> simp [rel]
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp [rel] at * <;>
      first | exact le_trans hxy hyz | exact le_trans hxy (le_trans h.le hyz) | assumption | trivial
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> simp [rel] at * <;>
      first | exact le_antisymm hxy hyx | exact False.elim (not_le_of_gt h (le_trans hyx hxy)) |
        exact False.elim (not_le_of_gt h (le_trans hxy hyx))

def optionEquiv : Inserted A a b h ≃ Option A where
  toFun := by intro x; cases x with | old x => exact some x | middle => exact none
  invFun := by intro x; cases x with | some x => exact old x | none => exact middle
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl

instance [Finite A] : Finite (Inserted A a b h) := Finite.of_injective optionEquiv optionEquiv.injective
instance : TopologicalSpace (Inserted A a b h) := Topology.upperSet _
instance : Topology.IsUpperSet (Inserted A a b h) := ⟨rfl⟩

def collapse : Inserted A a b h →o A where
  toFun := by intro x; cases x with | old x => exact x | middle => exact b
  monotone' := by
    intro x y hxy
    change rel x y at hxy
    cases x <;> cases y <;> simp [rel] at hxy ⊢ <;>
      first | assumption | exact le_trans hxy h.le

def embed : A →o Inserted A a b h := ⟨old,fun _ _ h => h⟩

def core : CoreEquiv (Inserted A a b h) A where
  toCore := collapse
  fromCore := embed
  left := (Fence.of_le (by
    intro x
    cases x with
    | old x => change (old (h:=h) x) ≤ old x; exact le_rfl
    | middle => change rel (middle (h:=h)) (old b); exact le_rfl)).symm
  right := Fence.refl _

theorem card [Finite A] : Nat.card (Inserted A a b h)=Nat.card A+1 := by
  rw [Nat.card_congr (optionEquiv (A:=A) (a:=a) (b:=b) (h:=h))]
  letI := Fintype.ofFinite A
  simp [Nat.card_eq_fintype_card]

end Inserted

theorem crown_01 {L : ℤ} (hL : 4≤L) (heL : L%2=0) :
    res L (by omega) 0 < res L (by omega) 1 := by
  apply lt_of_le_of_ne
  · exact res_adjacent_le heL (by norm_num : (0:ℤ)%2=0)
  · intro h
    have hh := res_eq_iff.mp h
    rw [Int.zero_emod,Int.emod_eq_of_lt (by norm_num : 0≤(1:ℤ)) (by omega : 1<L)] at hh
    omega

def fiveCycle := Inserted (Crown 4) (res 4 (by norm_num) 0) (res 4 (by norm_num) 1)
  (crown_01 (by norm_num) (by norm_num))

instance : PartialOrder fiveCycle := by unfold fiveCycle; infer_instance
instance : Finite fiveCycle := by unfold fiveCycle; infer_instance
instance : TopologicalSpace fiveCycle := Topology.upperSet _
instance : Topology.IsUpperSet fiveCycle := ⟨rfl⟩

theorem fiveCycle_card : Nat.card fiveCycle=5 := by
  unfold fiveCycle
  rw [Inserted.card,crown_card 4 (by norm_num)]
  norm_num

theorem fiveCycle_to_four : Nat.card (TopClasses fiveCycle (Crown 4))=5 := by
  have h := general_count (m:=2) (n:=2) (by norm_num) (by norm_num)
    (Inserted.core (A:=Crown 4) (a:=res 4 (by norm_num) 0) (b:=res 4 (by norm_num) 1)
      (h:=crown_01 (by norm_num) (by norm_num))) (CoreEquiv.refl (Crown 4))
  norm_num at h
  exact h

/-- None of the vertices of an alternating crown is an up or down beat point.
The two neighbours are distinct and incomparable; a vertex has no strict
comparable points on the opposite side of the parity. -/
theorem crown_no_up_beat {L : ℤ} (hL : 4≤L) (he : L%2=0) (a b : Crown L)
    (hab : a<b) : ¬ (∀ x, a<x → b≤x) := by
  intro hl
  have ha : a.val%2=0 := by
    rcases hab.le with h|⟨ha,_,_⟩
    · exact False.elim (hab.ne h)
    · exact ha
  have hb : b.val%2=1 := by
    rcases hab.le with h|⟨_,hb,_⟩
    · exact False.elim (hab.ne h)
    · exact hb
  let u := res L (by omega) (a.val+1)
  let v := res L (by omega) (a.val-1)
  have hu : u.val%2=1 := by change ((a.val+1)%L)%2=1; rw [parity_mod he]; omega
  have hv : v.val%2=1 := by change ((a.val-1)%L)%2=1; rw [parity_mod he]; omega
  have hau : a<u := lt_of_le_of_ne (Or.inr ⟨ha,hu,Or.inl rfl⟩) (by intro h; rw [h] at ha; omega)
  have hav : a<v := lt_of_le_of_ne (Or.inr ⟨ha,hv,Or.inr rfl⟩) (by intro h; rw [h] at ha; omega)
  have hbu : b=u := by rcases hl u hau with h|⟨h,_,_⟩; exact h; omega
  have hbv : b=v := by rcases hl v hav with h|⟨h,_,_⟩; exact h; omega
  have h := res_eq_iff.mp (hbu.symm.trans hbv)
  have := mod_inj_small (by omega : 0<L) h (by omega) (by omega)
  omega

theorem crown_no_down_beat {L : ℤ} (hL : 4≤L) (he : L%2=0) (a b : Crown L)
    (hab : b<a) : ¬ (∀ x, x<a → x≤b) := by
  intro hl
  have ha : a.val%2=1 := by
    rcases hab.le with h|⟨_,ha,_⟩
    · exact False.elim (hab.ne h)
    · exact ha
  have hb : b.val%2=0 := by
    rcases hab.le with h|⟨hb,_,_⟩
    · exact False.elim (hab.ne h)
    · exact hb
  let u := res L (by omega) (a.val+1)
  let v := res L (by omega) (a.val-1)
  have hu : u.val%2=0 := by change ((a.val+1)%L)%2=0; rw [parity_mod he]; omega
  have hv : v.val%2=0 := by change ((a.val-1)%L)%2=0; rw [parity_mod he]; omega
  have hua : u<a := lt_of_le_of_ne
    (by rw [←res_self a]; exact res_adjacent_ge he ha) (by intro h; rw [h] at hu; omega)
  have hva : v<a := by
    apply lt_of_le_of_ne
    · have h := res_adjacent_le (h:=(by omega : 0<L)) he (i:=a.val-1) (by omega)
      rw [sub_add_cancel,res_self] at h
      exact h
    · intro h; rw [h] at hv; omega
  have hub : u=b := by rcases hl u hua with h|⟨_,h,_⟩; exact h; omega
  have hvb : v=b := by rcases hl v hva with h|⟨_,h,_⟩; exact h; omega
  have h := res_eq_iff.mp (hub.trans hvb.symm)
  have := mod_inj_small (by omega : 0<L) h (by omega) (by omega)
  omega

end FiniteCircle
