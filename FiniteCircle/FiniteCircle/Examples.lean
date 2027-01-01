import FiniteCircle.Spaces

namespace FiniteCircle

theorem four_to_four_count : Nat.card (TopClasses (Crown 4) (Crown 4))=5 := by
  rw [← Nat.card_congr (topClassesEquiv (A:=Crown 4) (B:=Crown 4))]
  have h := class_count_closed 2 2 (by norm_num) (by norm_num)
  norm_num at h
  exact h

theorem six_to_four_count : Nat.card (TopClasses (Crown 6) (Crown 4))=3 := by
  rw [← Nat.card_congr (topClassesEquiv (A:=Crown 6) (B:=Crown 4))]
  have h := class_count_closed 3 2 (by norm_num) (by norm_num)
  norm_num at h
  exact h

theorem eight_to_four_count : Nat.card (TopClasses (Crown 8) (Crown 4))=7 := by
  rw [← Nat.card_congr (topClassesEquiv (A:=Crown 8) (B:=Crown 4))]
  have h := class_count_closed 4 2 (by norm_num) (by norm_num)
  norm_num at h
  exact h

def fourId : Crown 4 →o Crown 4 :=
  mapOfSeed (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 0 (by simp) (by norm_num) (by decide)

def fourHalfTurn : Crown 4 →o Crown 4 :=
  mapOfSeed (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 2 (by simp) (by norm_num) (by decide)

theorem four_same_increment :
    increment (by norm_num : 0<(4:ℤ)) fourId=4 ∧ increment (by norm_num : 0<(4:ℤ)) fourHalfTurn=4 := by
  constructor <;> first | unfold fourId | unfold fourHalfTurn
  all_goals rw [mapOfSeed_increment] <;> norm_num

theorem four_not_homotopic : ¬ (asContinuous fourId).Homotopic (asContinuous fourHalfTurn) := by
  intro hh
  have hf := fence_of_homotopic hh
  have heq := saturated_fence (by norm_num : 0<(4:ℤ)) (by norm_num : 4≤(4:ℤ))
    (by norm_num) (by norm_num) (Or.inl four_same_increment.1) hf
  have h0 := congrArg (fun f => values (by norm_num : 0<(4:ℤ)) f 0) heq
  unfold fourId fourHalfTurn at h0
  rw [mapOfSeed_value _ _ _ _ _ _ _ _ _ (by norm_num),mapOfSeed_value _ _ _ _ _ _ _ _ _ (by norm_num)] at h0
  norm_num at h0

def sixMap (a : ℤ) (ha : a%2=0) : Crown 6 →o Crown 4 :=
  project (by norm_num) (by norm_num) (by norm_num) (by norm_num) (P:=4) (by decide)
    (fun i => a+representative 6 4 i)
    (walk_translate (representative_walk (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ha)
    (by intro i; dsimp; rw [representative_period (by norm_num) i]; ring)

theorem sixMap_increment (a : ℤ) (ha : a%2=0) :
    increment (by norm_num : 0<(6:ℤ)) (sixMap a ha)=4 := by
  unfold sixMap
  exact increment_project (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) ..

theorem six_homotopic :
    (asContinuous (sixMap 0 (by norm_num))).Homotopic (asContinuous (sixMap 2 (by norm_num))) := by
  apply Fence.homotopic
  apply strict_class (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [sixMap_increment,sixMap_increment]
  · rw [sixMap_increment]; norm_num

end FiniteCircle
