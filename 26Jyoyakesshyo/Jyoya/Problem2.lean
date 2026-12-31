import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Problem 2. Sorting cyclic intervals by intersection and union

Represent each row by an edge from its start to the point just after its end.
Column differences force any successful strategy to connect every pair of endpoints.
Conversely, splicing consecutive edges costs one move and retires one endpoint.
-/

namespace Jyoya.Problem2

open Finset
variable {n k : ℕ}

/-- Both rows and entries are labelled cyclically, with zero corresponding to the first label. -/
abbrev Board (n : ℕ) := ZMod n → Set (ZMod n)

/-- Exactly the first `k` entries starting at `i` in the positive cyclic order. -/
def initial (n k : ℕ) : Board n := fun i => {x | (x - i).val < k}

/-- Both new rows refer to the old board. `Plays` enforces distinct indices. -/
def move (S : Board n) (i j : ZMod n) : Board n := fun a =>
  if a = i then S i ∩ S j else if a = j then S i ∪ S j else S a

/-- A play of exactly the specified length. -/
inductive Plays : Board n → ℕ → Board n → Prop
  | nil (S) : Plays S 0 S
  | cons {S T : Board n} {m : ℕ} {i j : ZMod n}
      (hne : i ≠ j) (tail : Plays (move S i j) m T) : Plays S (m + 1) T

/-- Every two rows are comparable by inclusion. -/
def Nested (S : Board n) : Prop := ∀ i j, S i ⊆ S j ∨ S j ⊆ S i

/-- All attainable play lengths ending at a nested family. -/
def costs (n k : ℕ) : Set ℕ := {m | ∃ T, Plays (initial n k) m T ∧ Nested T}

section Bounds

variable [NeZero n]

section Lower

open scoped Classical

/-- A column sum with an arbitrary integer weight on each row. -/
private noncomputable def col (S : Board n) (w : ZMod n → ℤ) (x : ZMod n) : ℤ :=
  ∑ i, if x ∈ S i then w i else 0

private lemma col_move (S : Board n) {w : ZMod n → ℤ} {i j : ZMod n}
    (hne : i ≠ j) (hw : w i = w j) (x : ZMod n) :
    col (move S i j) w x = col S w x := by
  have hi : i ∈ (univ : Finset (ZMod n)) := mem_univ _
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hne.symm, mem_univ _⟩
  unfold col
  rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ hj,
    ← add_sum_erase _ (fun a => if x ∈ S a then w a else 0) hi,
    ← add_sum_erase _ (fun a => if x ∈ S a then w a else 0) hj, ← add_assoc, ← add_assoc]
  congr 1
  · by_cases hx : x ∈ S i <;> by_cases hy : x ∈ S j <;>
      simp [move, hne.symm, hw, hx, hy]
  · refine sum_congr rfl fun a ha => ?_
    have ha' := mem_erase.mp ha
    simp [move, ha'.1, (mem_erase.mp ha'.2).1]

/-- Read the operations backwards, identifying the two labels at each move.
    Every assignment of weights to the remaining labels gives conserved column sums. -/
private lemma labels {S T : Board n} {m : ℕ} (h : Plays S m T) :
    ∃ p : ZMod n → ZMod n, n ≤ (univ.image p).card + m ∧
      ∀ w : ZMod n → ℤ, ∀ x, col S (w ∘ p) x = col T (w ∘ p) x := by
  induction h with
  | nil S => exact ⟨id, by simp [ZMod.card], fun _ _ => rfl⟩
  | @cons S T m i j hij _ ih =>
    obtain ⟨p, hp, hc⟩ := ih
    let g : ZMod n → ZMod n := fun a => if a = p j then p i else a
    refine ⟨g ∘ p, ?_, fun w x => ?_⟩
    · have hs : univ.image p ⊆ insert (p j) (univ.image (g ∘ p)) := by
        intro b hb
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
        by_cases h : p a = p j
        · exact mem_insert.mpr (.inl h)
        · exact mem_insert.mpr (.inr (mem_image.mpr ⟨a, ha, by simp [g, h]⟩))
      have := (card_le_card hs).trans (card_insert_le _ _)
      omega
    · have hw : (w ∘ g ∘ p) i = (w ∘ g ∘ p) j := by simp [g]
      exact (col_move S hij hw x).symm.trans (hc (w ∘ g) x)

private lemma jump (hk : 0 < k) (hn : k < n) (z : ZMod n) :
    ((z - 1).val + 1 = z.val ∧ z.val ≠ 0) ∨
    ((z - 1).val + 1 = n ∧ z.val = 0) := by
  have hone : (1 : ZMod n).val = 1 := by
    simpa using ZMod.val_natCast_of_lt (show 1 < n by omega)
  by_cases h : (z - 1).val + (1 : ZMod n).val < n
  · have ht := ZMod.val_add_of_lt h
    rw [sub_add_cancel] at ht
    omega
  · have ht := ZMod.val_add_of_le (le_of_not_gt h)
    rw [sub_add_cancel] at ht
    have := (z - 1).val_lt
    omega

/-- Passing from column `x - 1` to `x` adds one interval and removes one. -/
private lemma col_diff (hk : 0 < k) (hn : k < n) (w : ZMod n → ℤ) (x : ZMod n) :
    col (initial n k) w x - col (initial n k) w (x - 1) = w x - w (x - k) := by
  unfold col
  rw [← sum_sub_distrib]
  suffices ∀ i, ((if x ∈ initial n k i then w i else 0) -
      (if x - 1 ∈ initial n k i then w i else 0)) =
      ((if i = x then w i else 0) - (if i = x - k then w i else 0)) by
    simp_rw [this]
    simp [sum_sub_distrib]
  intro i
  have hz : i = x ↔ (x - i).val = 0 := by rw [ZMod.val_eq_zero, sub_eq_zero, eq_comm]
  have he : i = x - k ↔ (x - i).val = k := by
    rw [← ZMod.val_natCast_of_lt hn, (ZMod.val_injective n).eq_iff,
      ZMod.natCast_zmod_val, eq_sub_iff_add_eq, sub_eq_iff_eq_add, add_comm, eq_comm]
  have hi := jump hk hn (x - i)
  simp only [initial, Set.mem_ofPred_eq, sub_right_comm x 1 i, hz, he]
  split_ifs <;> omega

private lemma col_mono {S : Board n} {w : ZMod n → ℤ} {x y : ZMod n}
    (hw : ∀ i, 0 ≤ w i) (hxy : ∀ i, x ∈ S i → y ∈ S i) :
    col S w x ≤ col S w y := by
  refine sum_le_sum fun i _ => ?_
  by_cases h : x ∈ S i
  · simp [h, hxy i h]
  · simp [h]
    split <;> simp [hw i]

/-- Nested rows imply comparable columns. Hence a positive jump for one weight
    and a negative jump for another at the same position are impossible. -/
private lemma nested_labels {T : Board n} (hk : 0 < k) (hn : k < n) (ht : Nested T)
    {p : ZMod n → ZMod n}
    (hc : ∀ w : ZMod n → ℤ, ∀ x, col (initial n k) (w ∘ p) x = col T (w ∘ p) x)
    (i : ZMod n) : p (i + k) = p i := by
  let x := i + (k : ZMod n)
  change p x = p i
  by_contra h
  let wt (a b : ZMod n) : ℤ := if b = a then 1 else 0
  have nonneg (a b : ZMod n) : 0 ≤ (wt a ∘ p) b := by
    simp [wt]
    split <;> decide
  have hd (a : ZMod n) :
      col T (wt a ∘ p) x - col T (wt a ∘ p) (x - 1) = wt a (p x) - wt a (p i) := by
    rw [← hc, ← hc, col_diff hk hn]
    simp [x]
  have hp : col T (wt (p x) ∘ p) x - col T (wt (p x) ∘ p) (x - 1) = 1 := by
    rw [hd]
    simp [wt, Ne.symm h]
  have hm : col T (wt (p i) ∘ p) x - col T (wt (p i) ∘ p) (x - 1) = -1 := by
    rw [hd]
    simp [wt, h]
  by_cases hxy : ∀ a, x ∈ T a → x - 1 ∈ T a
  · have hle := sub_nonpos.mpr (col_mono (nonneg (p x)) hxy)
    rw [hp] at hle
    exact absurd hle (by decide)
  · push Not at hxy
    obtain ⟨a, ha, ha'⟩ := hxy
    have hyx : ∀ b, x - 1 ∈ T b → x ∈ T b := by
      intro b hb
      rcases ht a b with hab | hba
      · exact hab ha
      · exact (ha' (hba hb)).elim
    have hge := sub_nonneg.mpr (col_mono (nonneg (p i)) hyx)
    rw [hm] at hge
    exact absurd hge (by decide)

/-- Invariance under `k` implies invariance under `gcd n k` by Bézout. -/
private lemma image_bound (hn : k < n) (p : ZMod n → ZMod n)
    (hp : ∀ i, p (i + k) = p i) :
    (univ.image p).card ≤ n.gcd k := by
  let d := n.gcd k
  have step (i : ZMod n) (m : ℕ) : p (i + (k : ZMod n) * (m : ZMod n)) = p i := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, hp, ih]
  have hg : (k : ZMod n) * (k : ZMod n)⁻¹ = d := by
    rw [ZMod.mul_inv_eq_gcd, ZMod.val_natCast_of_lt hn, Nat.gcd_comm]
  have hs : univ.image p ⊆ (range d).image (fun m : ℕ => p (m : ZMod n)) := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    refine mem_image.mpr ⟨i.val % d, mem_range.mpr
      (Nat.mod_lt _ (Nat.gcd_pos_of_pos_left k (by omega))), ?_⟩
    have hi := step (↑(i.val % d)) ((k : ZMod n)⁻¹ * ↑(i.val / d)).val
    rw [ZMod.natCast_zmod_val, ← mul_assoc, hg, ← Nat.cast_mul, ← Nat.cast_add,
      Nat.mod_add_div, ZMod.natCast_zmod_val] at hi
    exact hi.symm
  exact (card_le_card hs).trans (card_image_le.trans_eq (card_range _))

/-- At least `n - gcd n k` comparisons are necessary. -/
theorem lowerBound (hk : 0 < k) (hn : k < n) {m : ℕ} (hm : m ∈ costs n k) :
    n - n.gcd k ≤ m := by
  obtain ⟨T, hT, ht⟩ := hm
  obtain ⟨p, hp, hc⟩ := labels hT
  have := image_bound hn p (nested_labels hk hn ht hc)
  omega

end Lower

section Upper

/-- The half-open arc from `a` to `b`, possibly wrapping through zero. -/
private def arc (a b : ZMod n) : Set (ZMod n) :=
  {x | (x - a).val < (b - a).val}

private lemma cut (a b x : ZMod n) :
    (x - a).val = (b - a).val + (x - b).val ∧ (b - a).val + (x - b).val < n ∨
    (x - a).val = (b - a).val + (x - b).val - n ∧ n ≤ (b - a).val + (x - b).val := by
  have h : (b - a) + (x - b) = x - a := by rw [add_comm, sub_add_sub_cancel]
  by_cases ht : (b - a).val + (x - b).val < n
  · exact Or.inl ⟨h ▸ ZMod.val_add_of_lt ht, ht⟩
  · exact Or.inr ⟨h ▸ ZMod.val_add_of_le (le_of_not_gt ht), le_of_not_gt ht⟩

/-- If the two arcs fit inside one turn, keep their union.
    If they make a full turn, keep their intersection. -/
private lemma splice (a b c : ZMod n) :
    (arc a b ∪ arc b c = arc a c ∧ arc a b ∩ arc b c = ∅) ∨
    (arc a b ∩ arc b c = arc a c ∧ arc a b ∪ arc b c = Set.univ) := by
  have hc := cut a b c
  have hb := (b - a).val_lt
  have hbc := (c - b).val_lt
  by_cases ht : (b - a).val + (c - b).val < n
  · left
    constructor <;> ext x <;>
      have hx := (x - b).val_lt <;>
      have hx' := cut a b x <;>
      simp only [arc, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq,
        Set.notMem_empty, iff_false] <;> omega
  · right
    constructor <;> ext x <;>
      have hx := (x - b).val_lt <;>
      have hx' := cut a b x <;>
      simp only [arc, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_univ, iff_true] <;> omega

/-- A fixed point marks a finished row. Other rows follow the permutation edges. -/
private def Aligned (S : Board n) (f : Equiv.Perm (ZMod n)) : Prop :=
  ∀ i, if f i = i then S i = ∅ ∨ S i = Set.univ else S i = arc i (f i)

/-- Replacing a path `a → b → c` by `a → c` and a fixed point `b` takes one move. -/
private lemma retire {S : Board n} {f : Equiv.Perm (ZMod n)} (hs : Aligned S f)
    {a b : ZMod n} (hab : a ≠ b) (ha : f a = b) :
    ∃ i j, i ≠ j ∧ Aligned (move S i j) ((Equiv.swap a b).trans f) := by
  have hb : f b ≠ b := fun h => hab (f.injective (ha.trans h.symm))
  have sa : S a = arc a b := by simpa [ha, hab.symm] using hs a
  have sb : S b = arc b (f b) := by simpa [hb] using hs b
  obtain ⟨i, j, hij, h1, h2, h3⟩ : ∃ i j, i ≠ j ∧
      move S i j a = arc a (f b) ∧ (move S i j b = ∅ ∨ move S i j b = Set.univ) ∧
      ∀ x, x ≠ a → x ≠ b → move S i j x = S x := by
    rcases splice a b (f b) with ⟨hu, hi⟩ | ⟨hi, hu⟩
    · refine ⟨b, a, hab.symm, ?_, Or.inl ?_, fun x hx hy => ?_⟩
      · simp [move, hab, sa, sb, Set.union_comm (arc b _), hu]
      · simp [move, sa, sb, Set.inter_comm (arc b _), hi]
      · simp [move, hx, hy]
    · refine ⟨a, b, hab, ?_, Or.inr ?_, fun x hx hy => ?_⟩
      · simp [move, sa, sb, hi]
      · simp [move, hab.symm, sa, sb, hu]
      · simp [move, hx, hy]
  refine ⟨i, j, hij, fun x => ?_⟩
  by_cases hx : x = a
  · subst x
    simp only [Equiv.trans_apply, Equiv.swap_apply_left, h1]
    split
    · rename_i h
      left
      ext z
      simp [arc, h]
    · trivial
  by_cases hy : x = b
  · subst x
    simpa [ha] using h2
  simpa [Equiv.swap_apply_of_ne_of_ne hx hy, h3 x hx hy] using hs x

/-- Every colour class retains one representative. Retiring an endpoint therefore
    costs at most the number of rows minus the number of distinct colours. -/
private lemma sort {β : Type} [DecidableEq β] (colour : ZMod n → β)
    (U : Finset (ZMod n)) (S : Board n) (f : Equiv.Perm (ZMod n))
    (hs : Aligned S f) (hc : ∀ i, colour (f i) = colour i)
    (hu : ∀ i, f i ≠ i → i ∈ U) :
    ∃ m T, Plays S m T ∧ Nested T ∧ m + (U.image colour).card ≤ U.card := by
  induction U using Finset.strongInductionOn generalizing S f with
  | _ U ih =>
    by_cases hall : ∀ i, f i = i
    · refine ⟨0, S, .nil _, ?_, by simpa using (card_image_le (f := colour) (s := U))⟩
      have h (i) : S i = ∅ ∨ S i = Set.univ := by simpa [hall] using hs i
      intro i j
      rcases h i with h1 | h1 <;> simp [h1]
    push Not at hall
    obtain ⟨a, ha⟩ := hall
    let b := f a
    have hab : a ≠ b := Ne.symm ha
    have haU := hu a ha
    have hbU : b ∈ U := hu b (fun h => hab (f.injective h.symm))
    have hc' : colour b = colour a := hc a
    let g := (Equiv.swap a b).trans f
    have cg (x) : colour (g x) = colour x := by
      simp only [g, Equiv.trans_apply, hc, Equiv.swap_apply_def]
      split_ifs with ha hb
      · exact hc'.trans (congrArg colour ha.symm)
      · exact hc'.symm.trans (congrArg colour hb.symm)
      · rfl
    have ug (x) (hx : g x ≠ x) : x ∈ U.erase b := by
      have hxb : x ≠ b := by
        intro h
        subst x
        exact hx (by simp [g, b])
      refine mem_erase.mpr ⟨hxb, ?_⟩
      by_cases hxa : x = a
      · exact hxa ▸ haU
      · exact hu x (by simpa [g, Equiv.swap_apply_of_ne_of_ne hxa hxb] using hx)
    have himg : U.image colour ⊆ (U.erase b).image colour := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      by_cases h : i = b
      · exact mem_image.mpr ⟨a, mem_erase.mpr ⟨hab, haU⟩, by rw [h, hc']⟩
      · exact mem_image.mpr ⟨i, mem_erase.mpr ⟨h, hi⟩, rfl⟩
    obtain ⟨i, j, hij, hg⟩ := retire hs hab rfl
    obtain ⟨m, T, hp, ht, hm⟩ := ih (U.erase b) (erase_ssubset hbU) _ g hg cg ug
    refine ⟨m + 1, T, .cons hij hp, ht, ?_⟩
    have := card_erase_add_one hbU
    have := card_le_card himg
    omega

/-- Splice arcs within the residue classes modulo `gcd n k`. -/
theorem upperBound (hk : 0 < k) (hn : k < n) :
    ∃ m ∈ costs n k, m ≤ n - n.gcd k := by
  let d := n.gcd k
  have : NeZero d := ⟨(Nat.gcd_pos_of_pos_left k (show 0 < n by omega)).ne'⟩
  let colour := ZMod.castHom (Nat.gcd_dvd_left n k) (ZMod d)
  let f := Equiv.addRight (k : ZMod n)
  have hs : Aligned (initial n k) f := by
    intro i
    have hi : i + (k : ZMod n) ≠ i := by
      intro h
      have h0 : (k : ZMod n) = 0 := add_left_cancel (h.trans (add_zero i).symm)
      have hv := ZMod.val_natCast_of_lt hn
      rw [h0, ZMod.val_zero] at hv
      omega
    simp [f, hi, initial, arc, ZMod.val_natCast_of_lt hn]
  have hc (i) : colour (f i) = colour i := by
    have h0 : (k : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff k d).mpr (Nat.gcd_dvd_right n k)
    simp [f, map_add, map_natCast, h0]
  obtain ⟨m, T, hp, ht, hm⟩ := sort colour univ _ f hs hc (fun _ _ => mem_univ _)
  have hsur : Function.Surjective colour := ZMod.castHom_surjective _
  rw [image_univ_of_surjective hsur, card_univ, card_univ, ZMod.card, ZMod.card] at hm
  exact ⟨m, ⟨T, hp, ht⟩, by omega⟩

end Upper

end Bounds

/-- The minimum number of simultaneous intersection/union operations. -/
theorem solution (hk : 0 < k) (hn : k < n) :
    IsLeast (costs n k) (n - n.gcd k) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, hm, hle⟩ := upperBound hk hn
  exact ⟨le_antisymm hle (lowerBound hk hn hm) ▸ hm, fun _ => lowerBound hk hn⟩

end Jyoya.Problem2
