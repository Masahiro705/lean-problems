import Jyoya.Problem2

/-!
# Problem 2. Cyclic intervals with labels 1 through n

Compare one-based labels and time-indexed sequences of boards with the modular
model. The correspondence preserves the set of all attainable lengths, which
also gives the minimum for integer inputs with ordinary integer subtraction.
-/

namespace Jyoya.Problem2.Audit

variable {n k m : ℕ}

abbrev Label (n : ℕ) := {i : ℕ // 1 ≤ i ∧ i ≤ n}
abbrev Position (n : ℕ) := Label n → Set (Label n)

/-- The successor of n is 1. -/
def nextLabel (i : Label n) : Label n :=
  if h : i.val = n then ⟨1, le_rfl, by have := i.property; omega⟩
  else ⟨i.val + 1, by omega, by have := i.property; omega⟩

def start (n k : ℕ) : Position n :=
  fun i => {x | ∃ t : ℕ, t < k ∧ nextLabel^[t] i = x}

/-- The two assignments read the same initial board A. -/
def Update (A B : Position n) (i j : Label n) : Prop :=
  B i = A i ∩ A j ∧ B j = A i ∪ A j ∧ ∀ a, a ≠ i → a ≠ j → B a = A a

def Step (A B : Position n) : Prop := ∃ i j, i ≠ j ∧ Update A B i j

/-- A sequence of states with exactly m transitions, ending at B. -/
def Trace (A : Position n) (m : ℕ) (B : Position n) : Prop :=
  ∃ s : ℕ → Position n, s 0 = A ∧ s m = B ∧ ∀ t < m, Step (s t) (s (t+1))

def Goal (B : Position n) : Prop :=
  ∀ i j, i ≠ j → B i ⊆ B j ∨ B j ⊆ B i

def attainable (n k : ℕ) : Set ℕ :=
  {m | ∃ B, Trace (start n k) m B ∧ Goal B}

theorem trace_zero {A B : Position n} : Trace A 0 B ↔ A = B := by
  constructor
  · rintro ⟨s, h, h', _⟩
    exact h.symm.trans h'
  · rintro rfl
    exact ⟨fun _ => A, rfl, rfl, by simp⟩

theorem trace_succ {A B : Position n} :
    Trace A (m+1) B ↔ ∃ U, Step A U ∧ Trace U m B := by
  constructor
  · rintro ⟨s, ha, hb, hs⟩
    exact ⟨s 1, ha ▸ hs 0 (by omega), fun t => s (t+1), rfl, hb, fun t ht => hs (t+1) (by omega)⟩
  · rintro ⟨U, h, s, hu, hb, hs⟩
    let r : ℕ → Position n
      | 0 => A
      | t+1 => s t
    refine ⟨r, rfl, hb, ?_⟩
    rintro (_|t) ht
    · change Step A (s 0)
      rwa [hu]
    · exact hs t (by omega)

section Positive
variable [NeZero n]

/-- Both the row index and the entry index are shifted by one. -/
def index (n : ℕ) [NeZero n] : Label n ≃ ZMod n where
  toFun i := ((i.val - 1 : ℕ) : ZMod n)
  invFun x := ⟨x.val + 1, by omega, x.val_lt⟩
  left_inv i := by
    apply Subtype.ext
    have := i.property
    change ((↑(i.val-1) : ZMod n).val + 1) = i.val
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega
  right_inv x := by
    change (↑(x.val + 1 - 1) : ZMod n) = x
    rw [Nat.succ_sub_one, ZMod.natCast_zmod_val]

theorem next_index (i : Label n) :
    index n (nextLabel i) = index n i + 1 := by
  have he : index n i + 1 = (i.val : ZMod n) := by
    change (↑(i.val - 1) : ZMod n) + 1 = _
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel i.property.1]
  rw [he]
  unfold nextLabel
  split
  · rename_i hi
    change (↑(1-1 : ℕ) : ZMod n) = _
    simp [hi]
  · change (↑(i.val+1-1 : ℕ) : ZMod n) = _
    rw [Nat.succ_sub_one]

theorem iterate_index (i : Label n) (t : ℕ) :
    index n (nextLabel^[t] i) = index n i + t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', next_index, ih, Nat.cast_succ, add_assoc]

/-- Starting with i, the first k labels are distinct and exhaust the row. -/
theorem row_bijective (i : Label n) (hn : k < n) :
    Function.Bijective (fun t : Fin k =>
      (⟨nextLabel^[t.val] i, t.val, t.isLt, rfl⟩ : ↥(start n k i))) := by
  constructor
  · intro a b h
    have e : index n (nextLabel^[a.val] i) = index n (nextLabel^[b.val] i) :=
      congrArg (fun x : ↥(start n k i) => index n x.val) h
    rw [iterate_index, iterate_index] at e
    have he := congrArg ZMod.val (add_left_cancel e)
    rw [ZMod.val_natCast_of_lt (a.isLt.trans hn), ZMod.val_natCast_of_lt (b.isLt.trans hn)] at he
    exact Fin.ext he
  · rintro ⟨x, t, ht, h⟩
    exact ⟨⟨t, ht⟩, Subtype.ext h⟩

def decode (S : Board n) : Position n := fun i => {x | index n x ∈ S (index n i)}

theorem start_eq (hn : k < n) : start n k = decode (initial n k) := by
  funext i
  apply Set.ext
  intro x
  change (∃ t : ℕ, t < k ∧ nextLabel^[t] i = x) ↔ (index n x - index n i).val < k
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [iterate_index, add_sub_cancel_left, ZMod.val_natCast_of_lt (ht.trans hn)]
    exact ht
  · intro h
    refine ⟨_, h, (index n).injective ?_⟩
    rw [iterate_index, ZMod.natCast_zmod_val, add_sub_cancel]

theorem decode_bijective : Function.Bijective (decode (n := n)) := by
  constructor
  · intro S T h
    funext i
    obtain ⟨a, rfl⟩ := (index n).surjective i
    apply Set.ext
    intro x
    obtain ⟨b, rfl⟩ := (index n).surjective x
    change b ∈ decode S a ↔ b ∈ decode T a
    rw [h]
  · intro B
    refine ⟨fun i => {x | (index n).symm x ∈ B ((index n).symm i)}, ?_⟩
    funext i
    apply Set.ext
    intro x
    simp [decode]

theorem update_exactly {S : Board n} {B : Position n} {i j : Label n} (hne : i ≠ j) :
    Update (decode S) B i j ↔ B = decode (move S (index n i) (index n j)) := by
  have hu : Update (decode S) (decode (move S (index n i) (index n j))) i j := by
    unfold Update
    refine ⟨?_, ?_, ?_⟩
    · ext x
      simp [decode, move]
    · ext x
      simp [decode, move, hne.symm]
    · intro a hi hj
      ext x
      simp [decode, move, hi, hj]
  constructor
  · intro h
    funext a
    by_cases ha : a = i
    · subst a
      exact h.1.trans hu.1.symm
    by_cases hb : a = j
    · subst a
      exact h.2.1.trans hu.2.1.symm
    exact (h.2.2 a ha hb).trans (hu.2.2 a ha hb).symm
  · rintro rfl
    exact hu

theorem step_iff {S : Board n} {B : Position n} :
    Step (decode S) B ↔ ∃ i j, i ≠ j ∧ B = decode (move S i j) := by
  constructor
  · rintro ⟨i,j,hij,h⟩
    exact ⟨_, _, (index n).injective.ne hij, (update_exactly hij).mp h⟩
  · rintro ⟨i,j,hij,h⟩
    obtain ⟨a,rfl⟩ := (index n).surjective i
    obtain ⟨b,rfl⟩ := (index n).surjective j
    have hab : a ≠ b := fun e => hij (congrArg _ e)
    exact ⟨a,b,hab, (update_exactly hab).mpr h⟩

theorem trace_iff {S T : Board n} :
    Trace (decode S) m (decode T) ↔ Plays S m T := by
  induction m generalizing S with
  | zero =>
    rw [trace_zero, decode_bijective.1.eq_iff]
    constructor
    · rintro rfl
      exact .nil _
    · intro h
      cases h
      rfl
  | succ m ih =>
    rw [trace_succ]
    constructor
    · rintro ⟨B,hb,h⟩
      obtain ⟨i,j,hij,rfl⟩ := step_iff.mp hb
      exact .cons hij (ih.mp h)
    · intro h
      cases h with
      | cons hij tail => exact ⟨_, step_iff.mpr ⟨_,_,hij,rfl⟩, ih.mpr tail⟩

theorem goal_iff (S : Board n) : Goal (decode S) ↔ Nested S := by
  have sub (a b : Label n) :
      decode S a ⊆ decode S b ↔ S (index n a) ⊆ S (index n b) := by
    constructor
    · intro h x hx
      obtain ⟨c,rfl⟩ := (index n).surjective x
      exact @h c hx
    · intro h x hx
      exact h hx
  constructor
  · intro h i j
    obtain ⟨a,rfl⟩ := (index n).surjective i
    obtain ⟨b,rfl⟩ := (index n).surjective j
    by_cases hab : a = b
    · subst a
      exact .inl (Set.Subset.rfl)
    exact (h a b hab).imp (sub a b).mp (sub b a).mp
  · intro h i j _
    exact (h _ _).imp (sub i j).mpr (sub j i).mpr

end Positive

/-- The two formulations have exactly the same feasible lengths. -/
theorem attainable_eq (hn : k < n) : attainable n k = costs n k := by
  have : NeZero n := ⟨by omega⟩
  apply Set.ext
  intro m
  change (∃ B, Trace (start n k) m B ∧ Goal B) ↔ ∃ T, Plays (initial n k) m T ∧ Nested T
  rw [start_eq hn]
  constructor
  · rintro ⟨B,h,hb⟩
    obtain ⟨T,rfl⟩ := decode_bijective.2 B
    exact ⟨T,trace_iff.mp h,(goal_iff _).mp hb⟩
  · rintro ⟨T,h,ht⟩
    exact ⟨_,trace_iff.mpr h,(goal_iff _).mpr ht⟩

theorem minimum (hk : 1 ≤ k) (hn : k < n) :
    IsLeast (attainable n k) (n - Nat.gcd n k) := by
  rw [attainable_eq hn]
  exact Jyoya.Problem2.solution hk hn

/-- Input integers and ordinary integer subtraction, as in the original question. -/
theorem minimum_int {k n : ℤ} (hk : 1 ≤ k) (hn : k < n) :
    IsLeast {m : ℤ | ∃ t ∈ attainable n.toNat k.toNat, (t : ℤ) = m} (n - Int.gcd n k) := by
  have hkn : k.toNat < n.toNat := by omega
  have hpos : 1 ≤ k.toNat := by omega
  have hle : n.toNat.gcd k.toNat < n.toNat :=
    (Nat.gcd_le_right _ hpos).trans_lt hkn
  have hg : Int.gcd n k = n.toNat.gcd k.toNat := by
    unfold Int.gcd
    rw [show n.natAbs = n.toNat by omega, show k.natAbs = k.toNat by omega]
  obtain ⟨h, hmin⟩ := minimum hpos hkn
  rw [hg]
  refine ⟨⟨_, h, by omega⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have ht' : n.toNat - n.toNat.gcd k.toNat ≤ t := hmin ht
  omega

end Jyoya.Problem2.Audit
