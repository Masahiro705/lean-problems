import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Int.Interval

/-! Integer lifts of monotone maps between crowns.
A nonconstant edge must have length one and respect the alternating parity.
The period is the number of source vertices, and the increment is the
signed traversal length (a multiple of the target circumference). -/
namespace FiniteCircle

def Edge (i a b : ℤ) : Prop :=
  b = a ∨ ((b = a + 1 ∨ b = a - 1) ∧ a % 2 = i % 2 ∧ b % 2 = (i+1) % 2)

def Walk (x : ℤ → ℤ) : Prop := ∀ i, Edge i (x i) (x (i+1))

def Period (L P : ℤ) (x : ℤ → ℤ) : Prop := ∀ i, x (i+L) = x i + P

theorem edge_bounds {i a b : ℤ} (h : Edge i a b) : a-1 ≤ b ∧ b ≤ a+1 := by
  rcases h with h|⟨h,_,_⟩ <;> omega

theorem edge_of_bounds {i a b : ℤ} (h₁ : a-1 ≤ b) (h₂ : b ≤ a+1)
    (h₃ : a ≠ b → a%2 = i%2) : Edge i a b := by
  by_cases h : a=b
  · exact Or.inl h.symm
  · right
    have he := h₃ h
    constructor
    · omega
    · exact ⟨he, by omega⟩

theorem edge_min {i a b c d : ℤ} (h : Edge i a b) (h' : Edge i c d) :
    Edge i (min a c) (min b d) := by
  rcases le_total a c with hac|hca <;> rcases le_total b d with hbd|hdb
  · simpa [min_eq_left hac,min_eq_left hbd] using h
  · rw [min_eq_left hac,min_eq_right hdb]
    have h₁ := edge_bounds h
    have h₂ := edge_bounds h'
    by_cases h'₁ : a=c
    · simpa [h'₁] using h'
    by_cases h'₂ : b=d
    · simpa [h'₂] using h
    rcases h with h|⟨h,ha,hb⟩ <;> rcases h' with h'|⟨h',hc,hd⟩ <;>
      try (apply edge_of_bounds <;> omega)
  · rw [min_eq_right hca,min_eq_left hbd]
    have h₁ := edge_bounds h
    have h₂ := edge_bounds h'
    by_cases h'₁ : a=c
    · simpa [← h'₁] using h
    by_cases h'₂ : b=d
    · simpa [h'₂] using h'
    rcases h with h|⟨h,ha,hb⟩ <;> rcases h' with h'|⟨h',hc,hd⟩ <;>
      try (apply edge_of_bounds <;> omega)
  · simpa [min_eq_right hca,min_eq_right hdb] using h'

theorem walk_min {x y : ℤ → ℤ} (hx : Walk x) (hy : Walk y) :
    Walk (fun i => min (x i) (y i)) := fun i => edge_min (hx i) (hy i)

theorem period_min {x y : ℤ → ℤ} {L P : ℤ} (hx : Period L P x)
    (hy : Period L P y) : Period L P (fun i => min (x i) (y i)) := by
  intro i
  simp only [hx i,hy i]
  omega

theorem walk_bounds {x : ℤ → ℤ} (hx : Walk x) (i : ℤ) (r : ℕ) :
    x i - r ≤ x (i+r) ∧ x (i+r) ≤ x i + r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := edge_bounds (hx (i+r))
    push_cast
    rw [show i+((r:ℤ)+1) = i+(r:ℤ)+1 by ring]
    omega

theorem increment_bound {x : ℤ → ℤ} {L P : ℤ} (hL : 0 ≤ L)
    (hx : Walk x) (hp : Period L P x) : -L ≤ P ∧ P ≤ L := by
  have h := walk_bounds hx 0 L.toNat
  rw [Int.toNat_of_nonneg hL] at h
  have hh := hp 0
  rw [zero_add] at hh
  rw [zero_add,hh] at h
  omega

/-- Blockers for lowering just the value at i. -/
def BlockRight (i a b : ℤ) : Prop := b=a+1 ∨ (b=a ∧ a%2=i%2)
def BlockLeft (i a b : ℤ) : Prop := b=a+1 ∨ (b=a ∧ a%2=i%2)

theorem lower_right {i a b : ℤ} (h : Edge i a b) :
    Edge i (a-1) b ↔ ¬ BlockRight i a b := by
  unfold Edge BlockRight at *
  omega

theorem lower_left {i a b : ℤ} (h : Edge (i-1) b a) :
    Edge (i-1) b (a-1) ↔ ¬ BlockLeft i a b := by
  unfold Edge BlockLeft at *
  omega

theorem blocker_right_in_defect {x z : ℤ → ℤ} (hx : Walk x) (hz : Walk z)
    {i : ℤ} (hd : z i < x i) (hle : ∀ j, z j ≤ x j)
    (hb : BlockRight i (x i) (x (i+1))) : z (i+1) < x (i+1) := by
  have h := hx i
  have h' := hz i
  have hl := hle (i+1)
  unfold BlockRight at hb
  unfold Edge at h h'
  omega

theorem blocker_left_in_defect {x z : ℤ → ℤ} (hx : Walk x) (hz : Walk z)
    {i : ℤ} (hd : z i < x i) (hle : ∀ j, z j ≤ x j)
    (hb : BlockLeft i (x i) (x (i-1))) : z (i-1) < x (i-1) := by
  have h := hx (i-1)
  have h' := hz (i-1)
  have hl := hle (i-1)
  rw [show i-1+1=i by ring] at h h'
  unfold BlockLeft at hb
  unfold Edge at h h'
  omega

theorem wrong_parity_flat {x : ℤ → ℤ} (hx : Walk x) {i : ℤ}
    (h : x i % 2 ≠ i % 2) : x (i-1)=x i ∧ x (i+1)=x i := by
  have hl := hx (i-1)
  have hr := hx i
  rw [show i-1+1=i by ring] at hl
  unfold Edge at hl hr
  omega

theorem no_blockers_wrong {x : ℤ → ℤ} (hx : Walk x) {i : ℤ}
    (h : x i % 2 ≠ i % 2) :
    ¬ BlockLeft i (x i) (x (i-1)) ∧ ¬ BlockRight i (x i) (x (i+1)) := by
  obtain ⟨hl,hr⟩ := wrong_parity_flat hx h
  simp [BlockLeft,BlockRight,hl,hr,h]

/-- If every positive defect has a blocker, an equal-value blocker
    would lead immediately to a sink. -/
theorem all_blockers_strict {x z : ℤ → ℤ} (hx : Walk x) (hz : Walk z)
    (hle : ∀ j, z j ≤ x j)
    (hs : ∀ i, z i < x i → BlockLeft i (x i) (x (i-1)) ∨ BlockRight i (x i) (x (i+1)))
    {i : ℤ} (hd : z i < x i) :
    x (i-1)=x i+1 ∨ x (i+1)=x i+1 := by
  rcases hs i hd with hb|hb
  · rcases hb with h|⟨h,hpar⟩
    · exact Or.inl h
    · have hd' := blocker_left_in_defect hx hz hd hle (Or.inr ⟨h,hpar⟩)
      have hh : x (i-1)%2 ≠ (i-1)%2 := by omega
      exact False.elim ((hs (i-1) hd').elim (no_blockers_wrong hx hh).1 (no_blockers_wrong hx hh).2)
  · rcases hb with h|⟨h,hpar⟩
    · exact Or.inr h
    · have hd' := blocker_right_in_defect hx hz hd hle (Or.inr ⟨h,hpar⟩)
      have hh : x (i+1)%2 ≠ (i+1)%2 := by omega
      exact False.elim ((hs (i+1) hd').elim (no_blockers_wrong hx hh).1 (no_blockers_wrong hx hh).2)

/-- If the right edge is a strict blocker, strict blockers propagate to the right. -/
theorem propagate_right {x z : ℤ → ℤ} (hx : Walk x) (hz : Walk z)
    (hle : ∀ j, z j ≤ x j)
    (hs : ∀ i, z i < x i → BlockLeft i (x i) (x (i-1)) ∨ BlockRight i (x i) (x (i+1)))
    {i : ℤ} (hd : z i < x i) (hr : x (i+1)=x i+1) (r : ℕ) :
    z (i+r)<x (i+r) ∧ x (i+r)=x i+r ∧ x (i+r+1)=x (i+r)+1 := by
  induction r with
  | zero => simp only [Nat.cast_zero,add_zero,sub_zero]; exact ⟨hd,trivial,hr⟩
  | succ r ih =>
    obtain ⟨hd',he,hr'⟩ := ih
    have hd'' := blocker_right_in_defect hx hz hd' hle (Or.inl hr')
    have hh := all_blockers_strict hx hz hle hs hd''
    rw [show i+(r:ℤ)+1-1=i+r by ring] at hh
    rw [Nat.cast_succ,← add_assoc]
    exact ⟨hd'',by omega,hh.resolve_left (by omega)⟩

theorem propagate_left {x z : ℤ → ℤ} (hx : Walk x) (hz : Walk z)
    (hle : ∀ j, z j ≤ x j)
    (hs : ∀ i, z i < x i → BlockLeft i (x i) (x (i-1)) ∨ BlockRight i (x i) (x (i+1)))
    {i : ℤ} (hd : z i < x i) (hr : x (i-1)=x i+1) (r : ℕ) :
    z (i-r)<x (i-r) ∧ x (i-r)=x i+r ∧ x (i-r-1)=x (i-r)+1 := by
  induction r with
  | zero => simp only [Nat.cast_zero,add_zero,sub_zero]; exact ⟨hd,trivial,hr⟩
  | succ r ih =>
    obtain ⟨hd',he,hr'⟩ := ih
    have hd'' := blocker_left_in_defect hx hz hd' hle (Or.inl hr')
    have hh := all_blockers_strict hx hz hle hs hd''
    rw [show i-(r:ℤ)-1+1=i-r by ring] at hh
    rw [Nat.cast_succ,sub_add_eq_sub_sub]
    exact ⟨hd'',by omega,hh.resolve_right (by omega)⟩

theorem strict_sink {x z : ℤ → ℤ} {L P : ℤ} (hL : 0 < L)
    (hP : -L < P ∧ P < L) (hx : Walk x) (hz : Walk z)
    (hp : Period L P x) (hle : ∀ j, z j ≤ x j)
    (hd : ∃ i, z i < x i) :
    ∃ i, z i < x i ∧ ¬ BlockLeft i (x i) (x (i-1)) ∧ ¬ BlockRight i (x i) (x (i+1)) := by
  by_contra! contra
  have hs : ∀ i, z i < x i → BlockLeft i (x i) (x (i-1)) ∨ BlockRight i (x i) (x (i+1)) := by
    intro i hi
    by_cases h : BlockLeft i (x i) (x (i-1))
    · exact Or.inl h
    · exact Or.inr (contra i hi h)
  obtain ⟨i,hi⟩ := hd
  rcases all_blockers_strict hx hz hle hs hi with hl|hr
  · have h := (propagate_left hx hz hle hs hi hl L.toNat).2.1
    rw [Int.toNat_of_nonneg (le_of_lt hL)] at h
    have hh := hp (i-L)
    rw [sub_add_cancel] at hh
    omega
  · have h := (propagate_right hx hz hle hs hi hr L.toNat).2.1
    rw [Int.toNat_of_nonneg (le_of_lt hL),hp i] at h
    omega

end FiniteCircle
