import RubikRU.Certificates

namespace RubikRU

def descending (k : Nat) (s : State) (m : Fin 6) : Bool :=
  decide (m.val < k ∧ label k (step m s)+1=label k s)

def nextMove (k : Nat) (s : State) : Option (Fin 6) :=
  (List.finRange 6).find? (descending k s)

def solveFuel (k : Nat) : Nat → State → List (Fin 6)
  | 0, _ => []
  | n+1, s =>
    match nextMove k s with
    | none => []
    | some m => m::solveFuel k n (step m s)

def solve (k : Nat) (s : State) : List (Fin 6) := solveFuel k (label k s) s

theorem solveFuel_correct (k : Nat) (hk : k=4 ∨ k=6) (cert : ∀ p : Fin 120, rowCheck k p = true)
    (d : Nat) (s : State) (hd : label k s = d) :
    allowed k (solveFuel k d s) ∧ walk s (solveFuel k d s) = solved ∧ (solveFuel k d s).length=d := by
  induction d generalizing s with
  | zero =>
    have h := (cell_properties (row_to_cell (cert s.1) s.2.isLt)).2.1.mp hd
    have hs : s=solved := Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    simp [solveFuel,walk,allowed,hs]
  | succ d ih =>
    obtain h0 | ⟨m,hm,he⟩ := (cell_properties (row_to_cell (cert s.1) s.2.isLt)).2.2.2
    · change label k s = 0 at h0; omega
    have h6 : k ≤ 6 := by omega
    let a : Fin 6 := ⟨m,by omega⟩
    have ha : descending k s a = true := decide_eq_true ⟨hm,he⟩
    cases hnext : nextMove k s with
    | none =>
      have hnone := List.find?_eq_none.mp hnext
      exact (hnone a (by simp) ha).elim
    | some b =>
      have hb := List.find?_some hnext
      have hp : b.val < k ∧ label k (step b s)+1=label k s := of_decide_eq_true hb
      obtain ⟨hw,hs,hl⟩ := ih (step b s) (by omega)
      rw [solveFuel,hnext]
      refine ⟨?_,hs,by simp [hl]⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hp.1
      · exact hw _ hm

theorem qSolve_optimal (s : State) :
    allowed 4 (solve 4 s) ∧ walk s (solve 4 s) = solved ∧
    (∀ w, allowed 4 w → walk s w = solved → (solve 4 s).length ≤ w.length) := by
  obtain ⟨ha,hs,hl⟩ := solveFuel_correct 4 (Or.inl rfl) qrows (label 4 s) s rfl
  refine ⟨ha,hs,fun w hw h => ?_⟩
  unfold solve
  rw [hl]
  exact (qtm_exact s).2 w hw h

theorem fSolve_optimal (s : State) :
    allowed 6 (solve 6 s) ∧ walk s (solve 6 s) = solved ∧
    (∀ w, allowed 6 w → walk s w = solved → (solve 6 s).length ≤ w.length) := by
  obtain ⟨ha,hs,hl⟩ := solveFuel_correct 6 (Or.inr rfl) frows (label 6 s) s rfl
  refine ⟨ha,hs,fun w hw h => ?_⟩
  unfold solve
  rw [hl]
  exact (ftm_exact s).2 w hw h

def farCount (k : Nat) : Nat := ((List.range 120).map fun p =>
  ((List.range 243).filter fun t => decide (distance k p t = bound k)).length).sum

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qFarthestCount : farCount 4 = 18 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fFarthestCount : farCount 6 = 22 := by decide +kernel

end RubikRU
