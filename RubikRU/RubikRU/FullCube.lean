import RubikRU.Structural
import RubikRU.EdgeWords
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Perm.Sign

namespace RubikRU
open Equiv
noncomputable section

abbrev Edge := Perm (Fin 7)
abbrev Cube3 := Cube × Edge

-- UR, BR, DR, FR, UF, UL, UB in this order; five other edges are fixed.
def edgeR : Edge := swap 0 3 * swap 0 2 * swap 0 1
def edgeU : Edge := swap 0 6 * swap 0 5 * swap 0 4

def edgeMove (m : Fin 6) : Edge :=
  ![edgeR,edgeU,edgeR⁻¹,edgeU⁻¹,edgeR*edgeR,edgeU*edgeU] m

def edgeWord : List (Fin 6) → Edge
  | [] => 1
  | m::w => edgeWord w * edgeMove m

def fullTurn (m : Fin 6) : Cube3 := (turn m,edgeMove m)

def fullGenerated : Subgroup Cube3 := Subgroup.closure ({fullTurn 0,fullTurn 1} : Set Cube3)

def fullWord : List (Fin 6) → Cube3
  | [] => 1
  | m::w => fullWord w * fullTurn m

theorem fullWord_edge (w : List (Fin 6)) : (fullWord w).2 = edgeWord w := by
  induction w with
  | nil => rfl
  | cons m w ih => simp only [fullWord, edgeWord, Prod.snd_mul, ih, fullTurn]

theorem fullWord_corner (s : State) (w : List (Fin 6)) :
    stateGroup (walk s w) = (fullWord w).1 * stateGroup s := by
  induction w generalizing s with
  | nil => simp [walk,fullWord]
  | cons m w ih =>
    simp only [walk,fullWord,Prod.fst_mul,fullTurn]
    rw [ih,step_group,mul_assoc]

theorem full_qturn_mem (m : Fin 6) (hm : m.val < 4) : fullTurn m ∈ fullGenerated := by
  have hR : fullTurn 0 ∈ fullGenerated := Subgroup.subset_closure (by simp)
  have hU : fullTurn 1 ∈ fullGenerated := Subgroup.subset_closure (by simp)
  fin_cases m
  · exact hR
  · exact hU
  · change fullTurn 2 ∈ fullGenerated
    have h : fullTurn 2 = (fullTurn 0)⁻¹ := Prod.ext (inv_turn 0) rfl
    rw [h]; exact fullGenerated.inv_mem hR
  · change fullTurn 3 ∈ fullGenerated
    have h : fullTurn 3 = (fullTurn 1)⁻¹ := Prod.ext (inv_turn 1) rfl
    rw [h]; exact fullGenerated.inv_mem hU
  · norm_num at hm
  · norm_num at hm

theorem full_word_mem (w : List (Fin 6)) (hw : allowed 4 w) : fullWord w ∈ fullGenerated := by
  induction w with
  | nil => exact fullGenerated.one_mem
  | cons m w ih =>
    exact fullGenerated.mul_mem (ih (fun a ha => hw a (List.mem_cons_of_mem _ ha))) (full_qturn_mem m (hw m (by simp)))

def cornerProjection : Cube3 →* Cube := MonoidHom.fst _ _
def edgeProjection : Cube3 →* Edge := MonoidHom.snd _ _

theorem corner_projection_top : fullGenerated.map cornerProjection = ⊤ := by
  rw [← structural_generated_eq_top]
  unfold fullGenerated generated
  rw [MonoidHom.map_closure]
  congr 1
  ext x
  simp [cornerProjection,fullTurn]

theorem corner_lift (c : Cube) : ∃ g : Cube3, g ∈ fullGenerated ∧ g.1=c := by
  have h : c ∈ fullGenerated.map cornerProjection := by rw [corner_projection_top]; trivial
  exact h

theorem adj_word_allowed (i : Fin 6) : allowed 4 (adjWords i) := by
  have h : ∀ j : Fin 6, ((adjWords j).all fun m => decide (m.val<4)) = true := by decide +kernel
  intro m hm
  exact of_decide_eq_true (List.all_eq_true.mp (h i) _ hm)

theorem adj_word_edge (i : Fin 6) : edgeWord (adjWords i) = swap i.castSucc i.succ := by
  apply Equiv.ext
  intro j
  revert i j
  decide +kernel

theorem edge_projection_top : fullGenerated.map edgeProjection = ⊤ := by
  apply top_unique
  intro x _
  have h : Submonoid.closure (Set.range fun i : Fin 6 => swap i.castSucc i.succ) ≤
      (fullGenerated.map edgeProjection).toSubmonoid := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    change swap i.castSucc i.succ ∈ fullGenerated.map edgeProjection
    exact ⟨fullWord (adjWords i),full_word_mem _ (adj_word_allowed i), by
      change (fullWord (adjWords i)).2 = _
      rw [fullWord_edge,adj_word_edge]⟩
  rw [Equiv.Perm.mclosure_swap_castSucc_succ] at h
  exact h (by trivial : x ∈ (⊤ : Submonoid Edge))

theorem edge_lift (e : Edge) : ∃ g : Cube3, g ∈ fullGenerated ∧ g.2=e := by
  have h : e ∈ fullGenerated.map edgeProjection := by rw [edge_projection_top]; trivial
  exact h

-- D=(R²U²)^3 acts trivially on corners and as a double transposition on
-- edges. D (RU²R)⁻¹ D (RU²R), in chronological order, is an edge-only 3-cycle.
def D : List (Fin 6) := [0,0,1,1,0,0,1,1,0,0,1,1]
def gizmo : List (Fin 6) := [0,1,1,0]
def pureEdgeWord : List (Fin 6) := D ++ gizmo.reverse.map invMove ++ D ++ gizmo

def threeCycle : Edge := swap 5 1 * swap 5 3

theorem D_corner : walk solved D = solved := by decide +kernel

theorem D_edge : edgeWord D = swap 4 6 * swap 1 3 := by
  apply Equiv.ext
  intro i
  revert i
  decide +kernel

theorem pure_edge_corner : walk solved pureEdgeWord = solved := by decide +kernel
theorem pure_edge_action : edgeWord pureEdgeWord = threeCycle := by
  apply Equiv.ext
  intro i
  revert i
  decide +kernel

theorem pure_edge_mem : ((1,threeCycle) : Cube3) ∈ fullGenerated := by
  have h := full_word_mem pureEdgeWord (by
    intro m hm
    have hc : (pureEdgeWord.all fun m => decide (m.val<4))=true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hc _ hm))
  have he := fullWord_corner solved pureEdgeWord
  rw [pure_edge_corner,stateGroup_solved,mul_one] at he
  have h' : fullWord pureEdgeWord = ((1,threeCycle) : Cube3) :=
    Prod.ext he.symm ((fullWord_edge _).trans pure_edge_action)
  exact h' ▸ h

theorem threeCycle_isThree : threeCycle.IsThreeCycle := by
  unfold threeCycle
  exact Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)

def edgeKernel : Subgroup Edge :=
  fullGenerated.comap (MonoidHom.inr Cube Edge)

theorem three_cycles_mem_kernel (c : Edge) (hc : c.IsThreeCycle) : c ∈ edgeKernel := by
  obtain ⟨e,he⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr
    (threeCycle_isThree.cycleType.trans hc.cycleType.symm))
  obtain ⟨g,hg,hge⟩ := edge_lift e
  have h := fullGenerated.mul_mem (fullGenerated.mul_mem hg pure_edge_mem) (fullGenerated.inv_mem hg)
  have hp : g*((1,threeCycle) : Cube3)*g⁻¹ = ((1,c):Cube3) := by
    apply Prod.ext
    · simp
    · change g.2*threeCycle*g.2⁻¹=c
      rw [hge,he]
  rw [hp] at h
  exact h

theorem even_edges_mem (e : Edge) (he : e ∈ alternatingGroup (Fin 7)) :
    ((1,e):Cube3) ∈ fullGenerated := by
  change e ∈ edgeKernel
  have h : Subgroup.closure { σ : Edge | σ.IsThreeCycle } ≤ edgeKernel := by
    apply (Subgroup.closure_le edgeKernel).mpr
    exact fun e he => three_cycles_mem_kernel e he
  rw [Equiv.Perm.closure_three_cycles_eq_alternating] at h
  exact h he

def cornerSign : Cube →* ℤˣ := Equiv.Perm.sign.comp (hPos.comp SemidirectProduct.rightHom)

def edgeSign : Edge →* ℤˣ := Equiv.Perm.sign

def compatible : Subgroup Cube3 where
  carrier := {g | cornerSign g.1 = edgeSign g.2}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change cornerSign (a.1*b.1) = edgeSign (a.2*b.2)
    change cornerSign a.1 = edgeSign a.2 at ha
    change cornerSign b.1 = edgeSign b.2 at hb
    rw [map_mul,map_mul,ha,hb]
  inv_mem' := by intro a ha; change cornerSign a.1⁻¹ = edgeSign a.2⁻¹; rw [map_inv,map_inv,ha]

theorem turn_R_position :
    hPos (turn 0).right = swap (2 : Fin 6) 3 * swap 2 4 * swap 2 5 := by
  apply Equiv.ext
  intro i
  change posAt (posNext 0 0) i = _
  have h := move_pos (0 : Fin 6) i
  change posAt (posNext 0 0) i = moveAt 0 i at h
  rw [h]
  revert i
  decide +kernel

theorem turn_U_position :
    hPos (turn 1).right = swap (0 : Fin 6) 3 * swap 0 2 * swap 0 1 := by
  apply Equiv.ext
  intro i
  change posAt (posNext 1 0) i = _
  have h := move_pos (1 : Fin 6) i
  change posAt (posNext 1 0) i = moveAt 1 i at h
  rw [h]
  revert i
  decide +kernel

set_option maxRecDepth 10000 in
theorem sign_R : cornerSign (turn 0) = -1 := by
  change Equiv.Perm.sign (hPos (turn 0).right) = _
  rw [turn_R_position]
  norm_num [map_mul, Equiv.Perm.sign_swap]

set_option maxRecDepth 10000 in
theorem sign_U : cornerSign (turn 1) = -1 := by
  change Equiv.Perm.sign (hPos (turn 1).right) = _
  rw [turn_U_position]
  norm_num [map_mul, Equiv.Perm.sign_swap]

theorem fullGenerated_le_compatible : fullGenerated ≤ compatible := by
  apply (Subgroup.closure_le compatible).mpr
  intro g hg
  rcases hg with rfl | h
  · change cornerSign (turn 0) = edgeSign edgeR
    rw [sign_R]
    norm_num [edgeSign,edgeR,map_mul,Equiv.Perm.sign_swap]
  · have h' : g = fullTurn 1 := h
    subst g
    change cornerSign (turn 1) = edgeSign edgeU
    rw [sign_U]
    norm_num [edgeSign,edgeU,map_mul,Equiv.Perm.sign_swap]

/-- The full 3x3x3 two-face group consists exactly of matching-parity pairs. -/
theorem fullGenerated_eq_compatible : fullGenerated = compatible := by
  apply le_antisymm fullGenerated_le_compatible
  intro g hg
  obtain ⟨h,hh,hc⟩ := corner_lift g.1
  have hcomp := fullGenerated_le_compatible hh
  have hg' : cornerSign g.1 = edgeSign g.2 := hg
  have hh' : cornerSign h.1 = edgeSign h.2 := hcomp
  have he : g.2*h.2⁻¹ ∈ alternatingGroup (Fin 7) := by
    apply Equiv.Perm.mem_alternatingGroup.mpr
    change edgeSign (g.2*h.2⁻¹)=1
    rw [map_mul,map_inv,← hg',← hh',hc,mul_inv_cancel]
  have hker := even_edges_mem _ he
  have heq : g*h⁻¹ = ((1,g.2*h.2⁻¹):Cube3) := by
    apply Prod.ext
    · change g.1*h.1⁻¹=1
      rw [hc,mul_inv_cancel]
    · rfl
  rw [← heq] at hker
  simpa using fullGenerated.mul_mem hker hh

def parityRep (c : Cube) : Edge := if cornerSign c = 1 then 1 else swap 0 1

theorem parityRep_sign (c : Cube) : edgeSign (parityRep c) = cornerSign c := by
  unfold parityRep
  rcases Int.units_eq_one_or (cornerSign c) with h | h
  · rw [if_pos h,h,map_one]
  · rw [if_neg (by rw [h]; decide),h]
    simp [edgeSign,Equiv.Perm.sign_swap]

def compatibleEquiv : compatible ≃ Cube × alternatingGroup (Fin 7) where
  toFun x := (x.val.1,⟨x.val.2*(parityRep x.val.1)⁻¹,by
    apply Equiv.Perm.mem_alternatingGroup.mpr
    change edgeSign (x.val.2*(parityRep x.val.1)⁻¹)=1
    rw [map_mul,map_inv,parityRep_sign,show cornerSign x.val.1=edgeSign x.val.2 from x.property,mul_inv_cancel]⟩)
  invFun x := ⟨(x.1,x.2.val*parityRep x.1),by
    change cornerSign x.1 = edgeSign (x.2.val*parityRep x.1)
    rw [map_mul,parityRep_sign,show edgeSign x.2.val=1 from Equiv.Perm.mem_alternatingGroup.mp x.2.property,one_mul]⟩
  left_inv x := by apply Subtype.ext; apply Prod.ext <;> simp
  right_inv x := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext; simp

theorem full_group_card : Nat.card fullGenerated = 73483200 := by
  rw [fullGenerated_eq_compatible,Nat.card_congr compatibleEquiv,Nat.card_prod,cube_card,
    nat_card_alternatingGroup,Nat.card_eq_fintype_card,Fintype.card_fin]
  norm_num

end
end RubikRU
