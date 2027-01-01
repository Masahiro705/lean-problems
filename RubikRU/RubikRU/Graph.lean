import RubikRU.Data
import Mathlib.Tactic

namespace RubikRU

def digit (b a i : Nat) : Nat := a / b^i % b

def posNext (m p : Nat) : Nat := digit 128 (positionTransitions[m]?.getD 0) p
def twistNext (m t : Nat) : Nat := digit 256 (twistTransitions[m]?.getD 0) t

def qLabel (p t : Nat) : Nat := digit 32 (qData[p]?.getD 0) t
def fLabel (p t : Nat) : Nat := digit 32 (fData[p]?.getD 0) t

abbrev State := Fin 120 × Fin 243
def solved : State := (0,0)

-- Exact checks on the factored transition tables.
theorem posNext_lt (m : Fin 6) (p : Fin 120) : posNext m p < 120 := by
  -- six rows of 120 digits
  revert p
  fin_cases m <;> decide +kernel

theorem twistNext_lt (m : Fin 6) (t : Fin 243) : twistNext m t < 243 := by
  revert t
  fin_cases m <;> decide +kernel

def step (m : Fin 6) (s : State) : State :=
  (⟨posNext m s.1, posNext_lt m s.1⟩, ⟨twistNext m s.2, twistNext_lt m s.2⟩)

def invMove (m : Fin 6) : Fin 6 := ![2,3,0,1,4,5] m

theorem invMove_lt {k : Nat} (hk : k = 4 ∨ k = 6) (m : Fin 6) (hm : m.val < k) :
    (invMove m).val < k := by
  rcases hk with rfl | rfl <;> fin_cases m <;> simp [invMove] at * <;> omega

theorem pos_inv (m : Fin 6) (p : Fin 120) :
    posNext (invMove m) (posNext m p) = p := by
  revert p
  fin_cases m <;> decide +kernel

theorem twist_inv (m : Fin 6) (t : Fin 243) :
    twistNext (invMove m) (twistNext m t) = t := by
  revert t
  fin_cases m <;> decide +kernel

theorem step_inv (m : Fin 6) (s : State) : step (invMove m) (step m s) = s := by
  apply Prod.ext
  · apply Fin.ext; exact pos_inv m s.1
  · apply Fin.ext; exact twist_inv m s.2

def distance (k : Nat) (p t : Nat) : Nat := if k = 4 then qLabel p t else fLabel p t

def bound (k : Nat) : Nat := if k = 4 then 17 else 14

-- A finite certificate checks a local Lipschitz bound (both directions),
-- a strictly descending neighbour, the unique zero, and the claimed maximum.
def cellCheck (k p t : Nat) : Bool :=
  let d := distance k p t
  let ns := (List.range k).map (fun m => distance k (posNext m p) (twistNext m t))
  decide (d ≤ bound k) &&
  (decide (d = 0) == decide (p = 0 ∧ t = 0)) &&
  ns.all (fun e => decide (e ≤ d+1 ∧ d ≤ e+1)) &&
  (decide (d = 0) || ns.any (fun e => decide (e+1 = d)))

def rowCheck (k p : Nat) : Bool :=
  (List.range 243).all (cellCheck k p)

theorem row_to_cell {k p t : Nat} (h : rowCheck k p = true) (ht : t < 243) :
    cellCheck k p t = true := by
  unfold rowCheck at h
  exact List.all_eq_true.mp h t (List.mem_range.mpr ht)

theorem cell_properties {k p t : Nat} (h : cellCheck k p t = true) :
    distance k p t ≤ bound k ∧
    (distance k p t = 0 ↔ p=0 ∧ t=0) ∧
    (∀ m < k, distance k (posNext m p) (twistNext m t) ≤ distance k p t+1 ∧
      distance k p t ≤ distance k (posNext m p) (twistNext m t)+1) ∧
    (distance k p t = 0 ∨ ∃ m < k, distance k (posNext m p) (twistNext m t)+1 = distance k p t) := by
  simp only [cellCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, List.mem_map, List.mem_range] at h
  -- Decidable equality of booleans is equivalent to the stated zero test.
  rcases h with ⟨⟨⟨hb,hz⟩,hl⟩,hd⟩
  have heq : decide (distance k p t = 0) = decide (p=0 ∧ t=0) := by simpa using hz
  refine ⟨hb,?_,?_,?_⟩
  · constructor <;> intro h
    · have hh : decide (distance k p t = 0) = true := decide_eq_true h
      rw [heq] at hh
      exact of_decide_eq_true hh
    · have hh : decide (p=0 ∧ t=0) = true := decide_eq_true h
      rw [← heq] at hh
      exact of_decide_eq_true hh
  · intro m hm
    exact hl _ ⟨m,hm,rfl⟩
  · rcases hd with h0 | ⟨e,⟨m,hm,rfl⟩,he⟩
    · exact Or.inl h0
    · exact Or.inr ⟨m,hm,he⟩

end RubikRU
