import RubikRU.Generated

namespace RubikRU

abbrev V3 := ℤ × ℤ × ℤ
abbrev Sticker8 := Fin 8 × ZMod 3

-- Coordinates are (right, up, front), with a fixed external frame.
def corner (i : Fin 8) : V3 :=
  ![(-1,1,1),(-1,1,-1),(1,1,-1),(1,1,1),(1,-1,1),(1,-1,-1),(-1,-1,1),(-1,-1,-1)] i

def normal (i : Fin 8) (j : ZMod 3) : V3 :=
  let (x,y,z) := corner i
  if j = 0 then (0,y,0)
  else if decide (j = 1) == decide (x*y*z = -1) then (x,0,0) else (0,0,z)

def rotate (m : Fin 2) (v : V3) : V3 :=
  if m = 0 then (v.1,v.2.2,-v.2.1) else (-v.2.2,v.2.1,v.1)

def onFace (m : Fin 2) (i : Fin 8) : Prop :=
  if m = 0 then (corner i).1 = 1 else (corner i).2.1 = 1

instance (m : Fin 2) (i : Fin 8) : Decidable (onFace m i) := by
  unfold onFace; infer_instance

def extendedPos (m : Fin 2) (i : Fin 8) : Fin 8 :=
  if h : i.val < 6 then ⟨(moveAt m ⟨i.val,h⟩).val, by omega⟩ else i

def extendedShift (m : Fin 2) (i : Fin 8) : ZMod 3 :=
  if h : i.val < 6 then moveShift m ⟨i.val,h⟩ else 0

/-- Each table move is the actual clockwise rigid face rotation on all corners. -/
theorem geometry_position (m : Fin 2) (i : Fin 8) :
    corner (extendedPos m i) = if onFace m i then rotate m (corner i) else corner i := by
  revert m i
  decide +kernel

theorem geometry_sticker (m : Fin 2) (i : Fin 8) (j : ZMod 3) :
    normal (extendedPos m i) (j + extendedShift m i) =
      if onFace m i then rotate m (normal i j) else normal i j := by
  revert m i j
  decide +kernel

theorem geometry_injective : Function.Injective (fun s : Sticker8 => (corner s.1, normal s.1 s.2)) := by
  intro a b
  revert a b
  decide +kernel

theorem fixed_corners (m : Fin 2) (i : Fin 8) (hi : 6 ≤ i.val) :
    extendedPos m i = i ∧ extendedShift m i = 0 := by
  simp [extendedPos, extendedShift, show ¬i.val < 6 by omega]

theorem half_R_pos (p : Fin 120) : posNext 4 p = posNext 0 (posNext 0 p) := by revert p; decide +kernel
theorem half_U_pos (p : Fin 120) : posNext 5 p = posNext 1 (posNext 1 p) := by revert p; decide +kernel
theorem half_R_tw (t : Fin 243) : twistNext 4 t = twistNext 0 (twistNext 0 t) := by revert t; decide +kernel
theorem half_U_tw (t : Fin 243) : twistNext 5 t = twistNext 1 (twistNext 1 t) := by revert t; decide +kernel

theorem step_half_R (s : State) : step 4 s = step 0 (step 0 s) := by
  apply Prod.ext
  · exact Fin.ext (half_R_pos s.1)
  · exact Fin.ext (half_R_tw s.2)

theorem step_half_U (s : State) : step 5 s = step 1 (step 1 s) := by
  apply Prod.ext
  · exact Fin.ext (half_U_pos s.1)
  · exact Fin.ext (half_U_tw s.2)

theorem turn_half_R : turn 4 = turn 0 * turn 0 := by
  unfold turn
  rw [step_half_R, step_group]
  rfl

theorem turn_half_U : turn 5 = turn 1 * turn 1 := by
  unfold turn
  rw [step_half_U, step_group]
  rfl

def twistWord : List (Fin 6) := [0,1,2,1,2,1,2,3,0,3,0,3]

/-- R U r U r U r u R u R u twists URF and DFR in opposite directions
and fixes all corner positions. Lowercase letters denote inverse moves. -/
theorem twist_word : walk solved twistWord = ((0,189) : State) := by decide +kernel

theorem twist_word_coordinates (i : Fin 6) :
    twAt 189 i = (![0,0,0,1,2,0] : Fin 6 → ZMod 3) i := by
  revert i; decide +kernel

-- Exact diameters of the actual generated sticker group.
theorem sticker_representable (g : stickerGroup) :
    ∃ s : State, stickerHom (stateGroup s) = g.val := by
  have h : g.val ∈ stickerHom.range :=
    Eq.mp (congrArg (fun S : Subgroup (Equiv.Perm Sticker) => g.val ∈ S) stickerGroup_eq_range) g.property
  obtain ⟨x,hx⟩ := h
  obtain ⟨s,hs⟩ := stateGroupEquiv.surjective x
  exact ⟨s, by rw [← hx, ← hs]; rfl⟩

theorem sticker_qtm_diameter :
    (∀ g : stickerGroup, ∃ w : List (Fin 6), allowed 4 w ∧ stickerWalk g.val w = 1 ∧ w.length ≤ 17) ∧
    (∃ g : stickerGroup, ∀ w : List (Fin 6), allowed 4 w → stickerWalk g.val w = 1 → 17 ≤ w.length) := by
  constructor
  · intro g
    obtain ⟨s,hs⟩ := sticker_representable g
    obtain ⟨w,hw,he,hl⟩ := qtm_diameter.1 s
    exact ⟨w,hw,by rw [← hs]; exact (stickerWalk_solved s w).2 he,hl⟩
  · obtain ⟨s,hs⟩ := qtm_diameter.2
    let g : stickerGroup := ⟨stickerHom (stateGroup s),by rw [stickerGroup_eq_range]; exact ⟨_,rfl⟩⟩
    exact ⟨g,fun w hw he => hs w hw ((stickerWalk_solved s w).1 he)⟩

theorem sticker_ftm_diameter :
    (∀ g : stickerGroup, ∃ w : List (Fin 6), allowed 6 w ∧ stickerWalk g.val w = 1 ∧ w.length ≤ 14) ∧
    (∃ g : stickerGroup, ∀ w : List (Fin 6), allowed 6 w → stickerWalk g.val w = 1 → 14 ≤ w.length) := by
  constructor
  · intro g
    obtain ⟨s,hs⟩ := sticker_representable g
    obtain ⟨w,hw,he,hl⟩ := ftm_diameter.1 s
    exact ⟨w,hw,by rw [← hs]; exact (stickerWalk_solved s w).2 he,hl⟩
  · obtain ⟨s,hs⟩ := ftm_diameter.2
    let g : stickerGroup := ⟨stickerHom (stateGroup s),by rw [stickerGroup_eq_range]; exact ⟨_,rfl⟩⟩
    exact ⟨g,fun w hw he => hs w hw ((stickerWalk_solved s w).1 he)⟩

end RubikRU
