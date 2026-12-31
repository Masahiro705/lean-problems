import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Multiset.Bind
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# 6. Counting invariant multisets by marking a single occurrence

For an endomorphism with finite fixed sets, walk from a marked element until
its multiplicity is exhausted. Each return that fits in the multiset accounts
for exactly one occurrence. This avoids a choice of cycle representatives.
-/

noncomputable section
namespace Jyoya.Problem6

open Finset
open scoped Classical

variable {α : Type} (g : α → α)

/-- The first k visits of the forward orbit, including repetitions. -/
private def walk (a : α) : ℕ → Multiset α
  | 0 => 0
  | k+1 => g^[k] a ::ₘ walk a k

private theorem walk_card (a : α) (k : ℕ) : (walk g a k).card = k := by
  induction k <;> simp_all [walk]

private theorem shift_walk (a : α) (k : ℕ) :
    g^[k] a ::ₘ walk g a k = a ::ₘ (walk g a k).map g := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk, Multiset.map_cons, ih, Function.iterate_succ_apply', Multiset.cons_swap]

private theorem closed_walk {a : α} {k : ℕ} (h : g^[k] a = a) :
    (walk g a k).map g = walk g a k := by
  have he := shift_walk g a k
  rw [h] at he
  exact (Multiset.cons_inj_right _).mp he.symm

/-- Before the next step, the unused visits obey the same balance identity,
with one incoming and one outgoing endpoint. -/
private theorem rest {s : Multiset α} (hs : s.map g = s) (a : α) (k : ℕ)
    (r : Multiset α) (hr : s = r + walk g a k) :
    a ::ₘ r = g^[k] a ::ₘ r.map g := by
  apply add_right_cancel (b := walk g a k)
  rw [Multiset.cons_add, ← hr, Multiset.cons_add, ← Multiset.add_cons,
      shift_walk, Multiset.add_cons, ← Multiset.map_add, ← hr, hs]

private theorem marks {s : Multiset α} (hs : s.map g = s) (a : α) :
    s.count a = ∑ i ∈ range s.card,
      if g^[i+1] a = a ∧ walk g a (i+1) ≤ s then 1 else 0 := by
  let left : ℕ → ℕ := fun k =>
    if walk g a k ≤ s then ((s - walk g a k).map g).count a else 0
  have step (k : ℕ) :
      left k = (if g^[k+1] a = a ∧ walk g a (k+1) ≤ s then 1 else 0) + left (k+1) := by
    by_cases h : walk g a (k+1) ≤ s
    · have h' := (Multiset.le_cons_self (walk g a k) (g^[k] a)).trans h
      obtain ⟨r,hr⟩ := Multiset.le_iff_exists_add.mp h
      have e : s = r + walk g a (k+1) := by rw [hr, add_comm]
      have e' : s - walk g a k = g^[k] a ::ₘ r := by
        rw [e, walk, Multiset.add_cons, ← Multiset.cons_add, Multiset.add_sub_cancel_right]
      simp only [left, if_pos h, if_pos h', e', Multiset.map_cons, Multiset.count_cons,
        h, and_true, Function.iterate_succ_apply']
      rw [e, Multiset.add_sub_cancel_right, eq_comm (a := a), add_comm]
    · simp only [left, h, and_false, if_false, add_zero]
      split
      next hk =>
        let r := s - walk g a k
        have er : s = r + walk g a k := (Multiset.sub_add_cancel hk).symm
        have hb := rest g hs a k r er
        have hn : g^[k] a ∉ r := by
          intro hm
          obtain ⟨u,hu⟩ := Multiset.exists_cons_of_mem hm
          apply h
          rw [er, hu, walk, Multiset.cons_add, Multiset.cons_le_cons_iff]
          exact Multiset.le_add_left _ _
        have he : g^[k] a = a :=
          (Multiset.mem_cons.mp (hb.symm ▸ Multiset.mem_cons_self _ _)).resolve_right hn
        rw [he, Multiset.cons_inj_right] at hb
        rw [he] at hn
        change (r.map g).count a = 0
        rw [← hb, Multiset.count_eq_zero_of_notMem hn]
      next => rfl
  have total (k : ℕ) :
      s.count a = (∑ i ∈ range k, if g^[i+1] a = a ∧ walk g a (i+1) ≤ s then 1 else 0)
        + left k := by
    induction k with
    | zero => simp [left, walk, hs, Multiset.zero_le]
    | succ k ih => rw [sum_range_succ, add_assoc, ← step, ← ih]
  have endpt : left s.card = 0 := by
    dsimp [left]
    split
    next h =>
      have es : s - s = 0 := by simpa using (Multiset.add_sub_cancel_right (s := (0 : Multiset α)) (t := s))
      rw [Multiset.eq_of_le_of_card_le h (walk_card g a s.card).ge, es]; simp
    next => rfl
  simpa only [endpt, add_zero] using total s.card

variable (F : ℕ → Finset α) (hF : ∀ i a, a ∈ F i ↔ g^[i+1] a = a)

include hF in
private theorem decompose_marks {s : Multiset α} (hs : s.map g = s) :
    s = ∑ i ∈ range s.card, ((F i).filter (fun a => walk g a (i+1) ≤ s)).val := by
  apply Multiset.ext.mpr
  intro a
  rw [marks g hs, Multiset.count_sum']
  apply sum_congr rfl
  intro i _
  rw [Multiset.count_eq_of_nodup (Finset.nodup _)]
  simp only [Finset.mem_val, mem_filter, hF]

include hF in
private theorem on_support {s : Multiset α} (hs : s.map g = s) :
    ∀ a ∈ s, a ∈ (range s.card).biUnion F := by
  intro a ha
  by_contra hn
  have h0 : s.count a = 0 := by
    rw [marks g hs]
    refine sum_eq_zero fun k hk => if_neg fun he => hn ?_
    exact mem_biUnion.mpr ⟨k,hk,(hF k a).mpr he.1⟩
  exact (Multiset.count_pos.mpr ha).ne' h0

/-- A finite carrier for the invariant multisets of a given size. -/
private def carrier (n : ℕ) : Finset (Multiset α) :=
  ((((range n).biUnion F).sym n).image fun s : Sym α n => (s : Multiset α)).filter fun s => s.map g = s

include hF in
private theorem mem_carrier {n : ℕ} {s : Multiset α} :
    s ∈ carrier g F n ↔ s.card = n ∧ s.map g = s := by
  rw [carrier, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨t,_,rfl⟩,hs⟩
    exact ⟨t.property, hs⟩
  · rintro ⟨rfl,hs⟩
    exact ⟨⟨Sym.mk s rfl, mem_sym_iff.mpr (on_support g F hF hs), rfl⟩, hs⟩

/- Removing a whole closed walk is a bijection onto the smaller carrier. -/
include hF in
private theorem carrier_filter {n k : ℕ} (hk : k ≤ n) {a : α} (ha : g^[k] a = a) :
    ((carrier g F n).filter (walk g a k ≤ ·)) =
      (carrier g F (n-k)).image (walk g a k + ·) := by
  ext s
  rw [mem_filter, mem_carrier g F hF, mem_image]
  constructor
  · rintro ⟨⟨hn,hs⟩, hw⟩
    obtain ⟨t,rfl⟩ := Multiset.le_iff_exists_add.mp hw
    rw [Multiset.map_add, closed_walk g ha] at hs
    rw [Multiset.card_add, walk_card] at hn
    exact ⟨t,(mem_carrier g F hF).2 ⟨by omega, add_left_cancel hs⟩,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨hc,hm⟩ := (mem_carrier g F hF).1 ht
    rw [Multiset.card_add, walk_card, hc, Multiset.map_add, closed_walk g ha,hm]
    exact ⟨⟨by omega,rfl⟩,Multiset.le_add_right _ _⟩

include hF in
private theorem marked_sum {R : Type} [CommSemiring R] (w : α → R) (n : ℕ) :
    ∑ s ∈ carrier g F n, (s.map w).sum =
      ∑ i ∈ range n, ((carrier g F (n-(i+1))).card : R) * ∑ a ∈ F i, w a := by
  have one (s : Multiset α) (hs : s ∈ carrier g F n) :
      (s.map w).sum = ∑ i ∈ range n, ∑ a ∈ F i,
        if walk g a (i+1) ≤ s then w a else 0 := by
    obtain ⟨hc,hm⟩ := (mem_carrier g F hF).mp hs
    let L : Multiset α →+ R := Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom w)
    have e := decompose_marks g F hF hm
    rw [hc] at e
    change L s = _
    conv => lhs; rw [e, map_sum]
    apply sum_congr rfl
    intro i _
    rw [← Finset.sum_filter]
    rfl
  rw [sum_congr rfl one]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [← Finset.sum_filter, carrier_filter g F hF (Nat.succ_le_of_lt (mem_range.mp hi))
    ((hF i a).mp ha), sum_const, card_image_of_injective _ (add_right_injective _), nsmul_eq_mul]

include hF in
private theorem count_carrier (hcard : ∀ i, (F i).card = 2^(i+1)) (n : ℕ) :
    (carrier g F n).card = 2^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 0
    · subst n
      have e : carrier g F 0 = {0} := by
        ext s
        rw [mem_carrier g F hF, Multiset.card_eq_zero, mem_singleton]
        exact and_iff_left_of_imp (by rintro rfl; simp)
      simp [e]
    have e := marked_sum g F hF (fun _ => (1 : ℕ)) n
    have lhs : (∑ s ∈ carrier g F n, (s.map fun _ => (1 : ℕ)).sum) =
        n * (carrier g F n).card := by
      calc
        _ = ∑ _s ∈ carrier g F n, n := by
          refine sum_congr rfl fun s hs => ?_
          simp [Multiset.map_const', ((mem_carrier g F hF).mp hs).1]
        _ = _ := by simp [mul_comm]
    rw [lhs] at e
    apply Nat.mul_left_cancel (Nat.pos_of_ne_zero h)
    rw [e]
    calc
      _ = ∑ _i ∈ range n, 2^n := by
        refine sum_congr rfl fun i hi => ?_
        have := mem_range.mp hi
        simp only [sum_const, hcard, smul_eq_mul, mul_one, Nat.cast_id]
        rw [ih _ (by omega), ← pow_add, Nat.sub_add_cancel (by omega)]
      _ = _ := by simp

/-- Marking one entry simultaneously counts all invariant multisets and their
weighted moments. The index i denotes a walk of positive length i+1. -/
theorem count_invariants (hF : ∀ i a, a ∈ F i ↔ g^[i+1] a = a)
    (hcard : ∀ i, (F i).card = 2^(i+1)) (n : ℕ) :
    ∃ T : Finset (Multiset α), (∀ s, s ∈ T ↔ s.card = n ∧ s.map g = s) ∧
      T.card = 2^n ∧ ∀ w : α → ℂ, ∑ s ∈ T, (s.map w).sum =
        ∑ i ∈ range n, 2^(n-(i+1)) * ∑ a ∈ F i, w a := by
  refine ⟨carrier g F n, fun _ => mem_carrier g F hF, count_carrier g F hF hcard n, ?_⟩
  intro w
  simpa only [count_carrier g F hF hcard, Nat.cast_pow, Nat.cast_ofNat] using
    marked_sum g F hF w n

end Jyoya.Problem6
