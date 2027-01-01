import RubikRU.PositionGroup
import RubikRU.Certificates
import Mathlib.GroupTheory.SemidirectProduct

namespace RubikRU
open scoped BigOperators
noncomputable section

def twistGroup : AddSubgroup (Fin 6 → ZMod 3) where
  carrier := {t | ∑ i, t i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change (∑ i, (a i + b i)) = 0
    rw [Finset.sum_add_distrib, ha, hb, zero_add]
  neg_mem' := by
    intro a ha
    change (∑ i, -a i) = 0
    rw [Finset.sum_neg_distrib, ha, neg_zero]

abbrev T := twistGroup

theorem twistGroup_sum (t : T) : ∑ i, t.val i = 0 := t.property

def twistIndex (t : Fin 243) : T := ⟨twAt t,tw_sum t⟩

def extendTwist (t : Fin 5 → ZMod 3) : T :=
  ⟨Fin.lastCases (-(∑ j, t j)) t, by
    change (∑ i : Fin 6, Fin.lastCases (-(∑ j, t j)) t i) = (0 : ZMod 3)
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, add_neg_cancel]⟩

/-- The six twists have one relation, so the twist group is Z/3Z^5. -/
def twistIso : T ≃+ (Fin 5 → ZMod 3) where
  toFun t i := t.val i.castSucc
  invFun := extendTwist
  left_inv t := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h := twistGroup_sum t
      rw [Fin.sum_univ_castSucc] at h
      change Fin.lastCases (-(∑ j : Fin 5, t.val j.castSucc)) (fun j => t.val j.castSucc) (Fin.last 5) = t.val (Fin.last 5)
      simp
      exact neg_eq_of_add_eq_zero_right h
    · simp [extendTwist]
  right_inv f := by funext i; simp [extendTwist]
  map_add' a b := rfl

theorem twistIndex_injective : Function.Injective twistIndex := by
  intro a b h
  exact twist_code_inj a b (congrArg Subtype.val h)

theorem twistIndex_bij : Function.Bijective twistIndex := by
  letI : Fintype T := Fintype.ofFinite T
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨twistIndex_injective,?_⟩
  rw [Fintype.card_congr twistIso.toEquiv, Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  norm_num

def twistEquiv : Fin 243 ≃ T := Equiv.ofBijective twistIndex twistIndex_bij

theorem twistIndex_zero : twistIndex 0 = 0 := by
  apply Subtype.ext
  funext i
  exact tw_solved i

def permuteTwist (p : H) (t : T) : T :=
  ⟨fun i => t.val ((hPos p)⁻¹ i), by
    change (∑ i, t.val ((hPos p)⁻¹ i)) = 0
    have h := Equiv.sum_comp ((hPos p)⁻¹) t.val
    rw [h, twistGroup_sum]⟩

def permuteAddEquiv (p : H) : T ≃+ T where
  toFun := permuteTwist p
  invFun := permuteTwist p⁻¹
  left_inv t := by
    apply Subtype.ext
    funext i
    change t.val ((hPos p)⁻¹ ((hPos p⁻¹)⁻¹ i)) = _
    rw [map_inv, inv_inv]
    simp
  right_inv t := by
    apply Subtype.ext
    funext i
    change t.val ((hPos p⁻¹)⁻¹ ((hPos p)⁻¹ i)) = _
    rw [map_inv, inv_inv]
    simp
  map_add' a b := rfl

/-- Destination coordinates are permuted by the position permutation. -/
def twistAction : H →* MulAut (Multiplicative T) where
  toFun p := (permuteAddEquiv p).toMultiplicative
  map_one' := by
    ext t i
    change (Multiplicative.toAdd t).val ((hPos (1:H))⁻¹ i) = (Multiplicative.toAdd t).val i
    simp
  map_mul' p q := by
    ext t i
    change (Multiplicative.toAdd t).val ((hPos (p*q))⁻¹ i) =
      (Multiplicative.toAdd t).val ((hPos q)⁻¹ ((hPos p)⁻¹ i))
    rw [map_mul, mul_inv_rev]
    rfl

abbrev Cube := Multiplicative T ⋊[twistAction] H

def stateGroup (s : State) : Cube := ⟨Multiplicative.ofAdd (twistIndex s.2),posIndex s.1⟩

def stateGroupEquiv : State ≃ Cube where
  toFun := stateGroup
  invFun g := (positionEquiv.symm g.right,twistEquiv.symm (Multiplicative.toAdd g.left))
  left_inv s := by
    apply Prod.ext
    · exact positionEquiv.symm_apply_apply s.1
    · exact twistEquiv.symm_apply_apply s.2
  right_inv g := by
    apply SemidirectProduct.ext
    · exact congrArg Multiplicative.ofAdd (twistEquiv.apply_symm_apply (Multiplicative.toAdd g.left))
    · exact positionEquiv.apply_symm_apply g.right

theorem cube_card : Nat.card Cube = 29160 := by
  rw [← Nat.card_congr stateGroupEquiv, Nat.card_eq_fintype_card, state_card]

theorem stateGroup_solved : stateGroup solved = 1 := by
  apply SemidirectProduct.ext
  · change Multiplicative.ofAdd (twistIndex 0) = Multiplicative.ofAdd 0
    rw [twistIndex_zero]
  · exact posIndex_zero

def turn (m : Fin 6) : Cube := stateGroup (step m solved)

theorem move_pos (m : Fin 6) (i : Fin 6) : posAt (posNext m 0) i = moveAt m i := by
  simpa [pos_solved] using pos_transition m (0 : Fin 120) i

theorem move_twist (m : Fin 6) (i : Fin 6) : twAt (twistNext m 0) (moveAt m i) = moveShift m i := by
  simpa [tw_solved] using twist_transition m (0 : Fin 243) i

theorem step_group (m : Fin 6) (s : State) :
    stateGroup (step m s) = turn m * stateGroup s := by
  apply SemidirectProduct.ext
  · -- compare each twist at its destination coordinate
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    funext j
    let p := hPos (posIndex ⟨posNext m 0,posNext_lt m 0⟩)
    obtain ⟨i,rfl⟩ := p.surjective j
    change twAt (twistNext m s.2) (p i) =
      twAt (twistNext m 0) (p i) + twAt s.2 (p⁻¹ (p i))
    rw [show p i = moveAt m i from move_pos m i]
    have hi : p⁻¹ (moveAt m i) = i := by rw [← move_pos m i]; exact p.symm_apply_apply i
    rw [hi, twist_transition, move_twist, add_comm]
  · apply hPos_injective
    exact hPos_transition m s.1

theorem inv_turn (m : Fin 6) : turn (invMove m) = (turn m)⁻¹ := by
  have h := congrArg stateGroup (step_inv m solved)
  rw [step_group, ← turn, stateGroup_solved] at h
  exact eq_inv_of_mul_eq_one_left h

end
end RubikRU
