import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators

/-!
# Subsets on a rooted incidence forest

Record the root bits and, on each oriented row, the set of children whose
bits disagree with their parent's bit. Recoverability and the count of all
possible records give a bijection. We then keep one or two subset sizes.
-/

namespace Sigma4
open Finset

def ones {I : Type} [Fintype I] (x : I → Bool) : ℕ :=
  ∑ i, if x i then 1 else 0

/-- The two allowed sizes agree when the row length is even. -/
abbrev Mask (t : ℕ) :=
  ↥((univ : Finset (Fin t)).powersetCard ((t+1)/2) ∪
    (univ : Finset (Fin t)).powersetCard ((t+2)/2))

theorem card_mask (t : ℕ) :
    2 * Fintype.card (Mask t) = (1 + (t+1)%2) * (t+1).choose ((t+1)/2) := by
  rw [Fintype.card_coe]
  let k := (t+1)/2
  by_cases even : (t+1)%2 = 0
  · rw [show (t+2)/2 = k by omega, show (t+1)/2 = k from rfl, union_idempotent,
      card_powersetCard, card_univ, Fintype.card_fin, even]
    have e : (t+1).choose k = t.choose k + t.choose k := by
      simpa only [show k-1+1 = k by omega, Nat.choose_symm_of_eq_add
        (show t = k-1+k by omega)] using Nat.choose_succ_succ' t (k-1)
    omega
  · have dis : Disjoint ((univ : Finset (Fin t)).powersetCard k)
        ((univ : Finset (Fin t)).powersetCard (k+1)) := by
      simp only [disjoint_left, mem_powersetCard_univ]
      omega
    rw [show (t+2)/2 = k+1 by omega, show (t+1)/2 = k from rfl,
      card_union_of_disjoint dis, card_powersetCard, card_powersetCard, card_univ,
      Fintype.card_fin, ← Nat.choose_succ_succ',
      Nat.choose_symm_of_eq_add (show t+1 = k+1+k by omega), show (t+1)%2 = 1 by omega]

structure Forest (I R J : Type) [Fintype I] [Fintype R] [Fintype J] where
  t : J → ℕ
  root : R → I
  parent : J → I
  child : (j : J) → Fin (t j) → I
  rank : I → ℕ
  color : I → ℕ
  size : Fintype.card I = Fintype.card R + ∑ j, t j
  cover : ∀ i, (∃ r, i = root r) ∨ (∃ j k, i = child j k)
  lower : ∀ j k, rank (parent j) < rank (child j k)
  same : ∀ j k, color (parent j) = color (child j k)

namespace Forest
variable {I R J : Type} [Fintype I] [Fintype R] [Fintype J] (T : Forest I R J)

private abbrev Record := (R → Bool) × (∀ j, Finset (Fin (T.t j)))

private def record (x : I → Bool) : T.Record :=
  (x ∘ T.root, fun j => univ.filter fun k => x (T.parent j) ^^ x (T.child j k))

private lemma recover : Function.Injective T.record := by
  intro x y h
  funext i
  induction i using (measure T.rank).wf.induction with
  | h i ih =>
    rcases T.cover i with ⟨r, rfl⟩ | ⟨j,k,rfl⟩
    · exact congrFun (congrArg Prod.fst h) r
    · have e : k ∈ (T.record x).2 j ↔ k ∈ (T.record y).2 j := by rw [h]
      simp only [record, mem_filter, mem_univ, true_and] at e
      rw [ih (T.parent j) (T.lower j k)] at e
      exact Bool.xor_right_inj.mp (Bool.eq_iff_iff.mpr e)

noncomputable section
private def records : (I → Bool) ≃ T.Record := by
  classical
  apply Equiv.ofBijective T.record
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨T.recover, ?_⟩
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fun, Fintype.card_pi, T.size, pow_add]
  simp only [Fintype.card_finset, Fintype.card_fin, Fintype.card_bool, prod_pow_eq_pow_sum]

abbrev Input := (R → Bool) × (∀ j, Mask (T.t j))

def bits (a : T.Input) : I → Bool := T.records.symm (a.1, fun j => (a.2 j).val)

private lemma restore (a : T.Input) :
    T.record (T.bits a) = (a.1, fun j => (a.2 j).val) :=
  T.records.apply_symm_apply _

theorem bits_inj : Function.Injective T.bits := by
  intro a b hab
  have h := congrArg T.record hab
  rw [T.restore, T.restore] at h
  obtain ⟨hr, hs⟩ := Prod.mk.inj h
  exact Prod.ext hr (funext fun j => Subtype.ext (congrFun hs j))

theorem bits_child (a : T.Input) (j : J) (k : Fin (T.t j)) :
    T.bits a (T.child j k) = (T.bits a (T.parent j) ^^ decide (k ∈ (a.2 j).val)) := by
  have mem : k ∈ (T.record (T.bits a)).2 j ↔ k ∈ (a.2 j).val := by rw [T.restore]
  simp only [record, mem_filter, mem_univ, true_and] at mem
  apply (Bool.xor_right_inj (x := T.bits a (T.parent j))).mp
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor, Bool.eq_iff_iff, decide_eq_true_eq]
  exact mem

/-- Flipping every root of one color preserves all disagreement sets. -/
def flip (c : ℕ) : T.Input ≃ T.Input :=
  Function.Involutive.toPerm (fun a : T.Input =>
    ((fun r => decide (T.color (T.root r) = c) ^^ a.1 r), a.2)) (by
      intro a
      exact Prod.ext (funext fun r => by simp) rfl)

theorem bits_flip (c : ℕ) (a : T.Input) (i : I) :
    T.bits (T.flip c a) i = (decide (T.color i = c) ^^ T.bits a i) := by
  induction i using (measure T.rank).wf.induction with
  | h i ih =>
    rcases T.cover i with ⟨r, rfl⟩ | ⟨j,k,rfl⟩
    · have hr (x : T.Input) : T.bits x (T.root r) = x.1 r :=
        congrFun (congrArg Prod.fst (T.restore x)) r
      rw [hr, hr]
      rfl
    · rw [T.bits_child, T.bits_child, ih (T.parent j) (T.lower j k), T.same, Bool.xor_assoc]
      rfl

def groupRows (j : J) : Fin (T.t j + 1) → I := Fin.cons (T.parent j) (T.child j)

theorem center_formula (a : T.Input) (j : J) :
    ones (fun k => T.bits a (T.groupRows j k)) =
    if T.bits a (T.parent j) then T.t j + 1 - (a.2 j).val.card else (a.2 j).val.card := by
  unfold ones
  rw [Fin.sum_univ_succ]
  simp only [groupRows, Fin.cons_zero, Fin.cons_succ, T.bits_child, ← card_filter]
  cases T.bits a (T.parent j)
  · simp
  · have hc : (univ.filter fun i => (true ^^ decide (i ∈ (a.2 j).val)) = true) = (a.2 j).valᶜ := by
      ext; simp
    rw [hc, card_compl, Fintype.card_fin]
    have h := card_le_univ (a.2 j).val
    rw [Fintype.card_fin] at h
    simp only [ite_true]
    omega

theorem central (a : T.Input) (j : J) :
    (T.t j + 1) / 2 ≤ ones (fun k => T.bits a (T.groupRows j k)) ∧
      ones (fun k => T.bits a (T.groupRows j k)) ≤ (T.t j + 2) / 2 := by
  rw [T.center_formula]
  have h := (a.2 j).property
  simp only [mem_union, mem_powersetCard_univ] at h
  split <;> omega

def spread (t : ℕ) := 1 + (t + 1)%2

def centralCount (a : T.Input) (j : J) : Fin (spread (T.t j)) :=
  ⟨ones (fun k => T.bits a (T.groupRows j k)) - (T.t j + 1)/2, by
    have := T.central a j
    unfold spread
    omega⟩

theorem centralCount_eq {a b : T.Input} (j : J)
    (h : T.centralCount a j = T.centralCount b j) :
    ones (fun k => T.bits a (T.groupRows j k)) =
      ones (fun k => T.bits b (T.groupRows j k)) := by
  have ha := (T.central a j).1
  have hb := (T.central b j).1
  replace h := congrArg Fin.val h
  dsimp only [centralCount] at h
  omega

def regular {d : ℕ} (row : Fin d → I) (a : T.Input) : Fin (d+1) :=
  ⟨ones (fun k => T.bits a (row k)), Nat.lt_succ_of_le (by
    rw [ones, ← card_filter]
    exact (card_le_univ _).trans_eq (Fintype.card_fin d))⟩

variable {U : Type}

def degree (d : U → ℕ) : J ⊕ U → ℕ := Sum.elim (fun j => T.t j + 1) d

def rowMap {d : U → ℕ} (row : ∀ u, Fin (d u) → I) :
    ∀ q, Fin (T.degree d q) → I
  | .inl j => T.groupRows j
  | .inr u => row u

end
end Forest
end Sigma4
