import FiniteCircle.Fence
import FiniteCircle.Descent
import Mathlib.Topology.Order.UpperLowerSetTopology
import Mathlib.Data.Fintype.Card

namespace FiniteCircle

/-- A crown of circumference L. In the classification L is positive even. -/
structure Crown (L : ℤ) where
  val : ℤ
  nonneg : 0 ≤ val
  lt_len : val < L
deriving DecidableEq

@[ext] theorem Crown.ext' {L : ℤ} {a b : Crown L} (h : a.val=b.val) : a=b := by
  cases a; cases b; cases h; rfl

instance {L : ℤ} : PartialOrder (Crown L) where
  le a b := a=b ∨ (a.val%2=0 ∧ b.val%2=1 ∧
    (b.val = (a.val+1)%L ∨ b.val=(a.val-1)%L))
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl|⟨ha,hb,_⟩
    · exact hbc
    rcases hbc with rfl|⟨hb',hc,_⟩
    · exact Or.inr ⟨ha,hb,by assumption⟩
    · omega
  le_antisymm a b hab hba := by
    rcases hab with h|⟨ha,hb,_⟩
    · exact h
    rcases hba with h|⟨hb',ha',_⟩
    · exact h.symm
    · omega

instance {L : ℤ} : Finite (Crown L) :=
  Finite.of_injective (fun a : Crown L => (⟨a.val.toNat,by have := a.lt_len; have := a.nonneg; omega⟩ : Fin L.toNat))
    (by intro a b h; apply Crown.ext'; have hh := congrArg Fin.val h; change a.val.toNat=b.val.toNat at hh; have := a.nonneg; have := b.nonneg; omega)

instance {L : ℤ} : TopologicalSpace (Crown L) := Topology.upperSet _
instance {L : ℤ} : Topology.IsUpperSet (Crown L) := ⟨rfl⟩

def res (L : ℤ) (h : 0<L) (i : ℤ) : Crown L :=
  ⟨i%L,Int.emod_nonneg _ (ne_of_gt h),Int.emod_lt_of_pos _ h⟩

@[simp] theorem res_val {L : ℤ} {h : 0<L} (i : ℤ) : (res L h i).val=i%L := rfl
theorem res_self {L : ℤ} {h : 0<L} (a : Crown L) : res L h a.val=a :=
  Crown.ext' (Int.emod_eq_of_lt a.nonneg a.lt_len)
theorem res_eq_iff {L : ℤ} {h : 0<L} {i j : ℤ} :
    res L h i = res L h j ↔ i%L=j%L :=
  ⟨congrArg Crown.val,fun h => Crown.ext' h⟩

theorem parity_mod {L : ℤ} (he : L%2=0) (i : ℤ) : (i%L)%2=i%2 := by
  have h := Int.emod_add_mul_ediv i L
  have h' : (L*(i/L))%2=0 := by rw [Int.mul_emod,he]; simp
  omega

theorem res_period {L : ℤ} {h : 0<L} (i : ℤ) :
    res L h (i+L)=res L h i := res_eq_iff.mpr (Int.add_emod_right ..)

theorem res_add_one {L : ℤ} (i : ℤ) :
    (i%L+1)%L=(i+1)%L := Int.emod_add_emod ..
theorem res_sub_one {L : ℤ} (i : ℤ) :
    (i%L-1)%L=(i-1)%L := by
  simp only [sub_eq_add_neg,Int.emod_add_emod]

theorem res_adjacent_le {L : ℤ} {h : 0<L} (he : L%2=0) {i : ℤ} (hi : i%2=0) :
    res L h i ≤ res L h (i+1) := by
  right
  simp only [res_val, parity_mod he]
  exact ⟨hi,by omega,Or.inl (res_add_one (L:=L) i).symm⟩

theorem res_adjacent_ge {L : ℤ} {h : 0<L} (he : L%2=0) {i : ℤ} (hi : i%2=1) :
    res L h (i+1) ≤ res L h i := by
  right
  simp only [res_val, parity_mod he]
  exact ⟨by omega,hi,Or.inr (by rw [res_sub_one]; congr 1; omega)⟩

theorem edge_res {B : ℤ} {hB : 0<B} (he : B%2=0) {i a b : ℤ} (h : Edge i a b) :
    (i%2=0 → res B hB a ≤ res B hB b) ∧
    (i%2=1 → res B hB b ≤ res B hB a) := by
  rcases h with rfl|⟨hh,ha,hb⟩
  · exact ⟨fun _ => le_rfl,fun _ => le_rfl⟩
  constructor <;> intro hi <;> right
  · simp only [res_val,parity_mod he]
    refine ⟨by omega,by omega,?_⟩
    rcases hh with rfl|rfl
    · left; exact (res_add_one (L:=B) a).symm
    · right; exact (res_sub_one (L:=B) a).symm
  · simp only [res_val,parity_mod he]
    refine ⟨by omega,by omega,?_⟩
    rcases hh with rfl|rfl
    · right; rw [res_sub_one]; congr 1; ring
    · left; rw [res_add_one]; congr 1; ring

theorem period_projection {L B P : ℤ} {hB : 0<B} {x : ℤ → ℤ}
    (hp : Period L P x) (hPB : B ∣ P) (i : ℤ) :
    res B hB (x i) = res B hB (x (i%L)) := by
  apply res_eq_iff.mpr
  obtain ⟨k,hk⟩ := hPB
  rw [period_mod hp i,hk,Int.add_emod,Int.mul_emod]
  simp [Int.mul_emod]

/-- A periodic lift induces an actual monotone map of crown posets. -/
def project {L B P : ℤ} (hL : 0<L) (hB : 0<B) (heL : L%2=0) (heB : B%2=0)
    (hPB : B ∣ P) (x : ℤ → ℤ) (hx : Walk x) (hp : Period L P x) :
    Crown L →o Crown B where
  toFun a := res B hB (x a.val)
  monotone' := by
    intro a b h
    rcases h with rfl|⟨ha,hb,hh⟩
    · exact le_rfl
    rcases hh with hh|hh
    · change res B hB (x a.val) ≤ res B hB (x b.val)
      rw [hh,← period_projection hp hPB]
      exact (edge_res heB (hx a.val)).1 ha
    · change res B hB (x a.val) ≤ res B hB (x b.val)
      rw [hh,← period_projection hp hPB]
      have h := (edge_res (hB:=hB) heB (hx (a.val-1))).2 (by omega)
      simpa using h

theorem project_res {L B P : ℤ} (hL : 0<L) (hB : 0<B)
    (heL : L%2=0) (heB : B%2=0) (hPB : B ∣ P)
    (x : ℤ → ℤ) (hx : Walk x) (hp : Period L P x) (i : ℤ) :
    project hL hB heL heB hPB x hx hp (res L hL i)=res B hB (x i) :=
  (period_projection hp hPB i).symm

end FiniteCircle
