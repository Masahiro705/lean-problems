import RubikRU.Graph

namespace RubikRU

def allowed (k : Nat) (w : List (Fin 6)) : Prop := ∀ m ∈ w, m.val < k

def walk (s : State) : List (Fin 6) → State
  | [] => s
  | m::w => walk (step m s) w

theorem walk_append (s : State) (a b : List (Fin 6)) : walk s (a++b) = walk (walk s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons m a ih => simp [walk, ih]

theorem walk_inverse (s : State) (w : List (Fin 6)) :
    walk (walk s w) (w.reverse.map invMove) = s := by
  induction w generalizing s with
  | nil => rfl
  | cons m w ih =>
    rw [List.reverse_cons, List.map_append, walk_append]
    change walk (walk (walk (step m s) w) (w.reverse.map invMove)) [invMove m] = s
    rw [ih]
    exact step_inv m s

def label (k : Nat) (s : State) : Nat := distance k s.1 s.2

-- The local certificate implies the exact distance with no reliance on the
-- algorithm that generated the labels.
theorem exact_from_certificate (k : Nat) (hk : k=4 ∨ k=6)
    (cert : ∀ p : Fin 120, rowCheck k p = true) :
    ∀ s : State,
    (∃ w : List (Fin 6), allowed k w ∧ walk s w = solved ∧ w.length = label k s) ∧
    (∀ w : List (Fin 6), allowed k w → walk s w = solved → label k s ≤ w.length) := by
  have h6 : k ≤ 6 := by omega
  have prop (s : State) := cell_properties (row_to_cell (cert s.1) s.2.isLt)
  have hzero (s : State) : label k s = 0 ↔ s = solved := by
    rw [label, (prop s).2.1]
    constructor
    · rintro ⟨hp,ht⟩
      exact Prod.ext (Fin.ext hp) (Fin.ext ht)
    · intro h; rw [h]; decide
  have hlip (s : State) (m : Fin 6) (hm : m.val < k) :
      label k s ≤ label k (step m s) + 1 := (prop s).2.2.1 m hm |>.2
  have hdesc (s : State) (h : label k s ≠ 0) :
      ∃ m : Fin 6, m.val < k ∧ label k (step m s)+1=label k s := by
    rcases (prop s).2.2.2 with h0 | ⟨m,hm,he⟩
    · exact (h h0).elim
    · exact ⟨⟨m,by omega⟩,hm,he⟩
  have existPath (d : Nat) : ∀ s : State, label k s = d →
      ∃ w : List (Fin 6), allowed k w ∧ walk s w = solved ∧ w.length = d := by
    induction d with
    | zero =>
      intro s hs
      exact ⟨[], by simp [allowed], (hzero s).mp hs, rfl⟩
    | succ d ih =>
      intro s hs
      obtain ⟨m,hm,he⟩ := hdesc s (by omega)
      obtain ⟨w,hw,hwalk,hlen⟩ := ih (step m s) (by omega)
      refine ⟨m::w, ?_, hwalk, by simp [hlen]⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact hm
      · exact hw a hmem
  have lower (w : List (Fin 6)) : ∀ s : State, allowed k w → walk s w = solved → label k s ≤ w.length := by
    induction w with
    | nil => intro s _ h; simp [walk] at h; rw [h, (hzero solved).mpr rfl]; simp
    | cons m w ih =>
      intro s hw h
      have hm := hw m (by simp)
      have ht : allowed k w := fun a ha => hw a (List.mem_cons_of_mem _ ha)
      have h' := ih (step m s) ht h
      have h'' := hlip s m hm
      simp only [List.length_cons]
      omega
  intro s
  exact ⟨existPath (label k s) s rfl, fun w => lower w s⟩

theorem reverse_allowed {k : Nat} (hk : k = 4 ∨ k = 6) {w : List (Fin 6)} (hw : allowed k w) :
    allowed k (w.reverse.map invMove) := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  exact invMove_lt hk a (hw a (List.mem_reverse.mp ha))

theorem reaching_from_solved {k : Nat} (hk : k=4 ∨ k=6)
    (cert : ∀ p : Fin 120, rowCheck k p = true) (s : State) :
    ∃ w : List (Fin 6), allowed k w ∧ walk solved w = s := by
  obtain ⟨w,hw,hwalk,_⟩ := (exact_from_certificate k hk cert s).1
  refine ⟨w.reverse.map invMove, reverse_allowed hk hw, ?_⟩
  rw [← hwalk, walk_inverse]

end RubikRU
