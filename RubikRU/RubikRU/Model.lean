import RubikRU.Metric
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Fin

namespace RubikRU
open scoped BigOperators

def posAt (p : Nat) (i : Fin 6) : Fin 6 := ⟨digit 6 (posData[p]?.getD 0) i, Nat.mod_lt _ (by decide)⟩
def colorAt (p : Nat) (i : Fin 5) : Fin 5 := ⟨digit 5 (colorData[p]?.getD 0) i, Nat.mod_lt _ (by decide)⟩
def moveAt (m : Nat) (i : Fin 6) : Fin 6 := ⟨digit 6 (movePosData[m]?.getD 0) i, Nat.mod_lt _ (by decide)⟩
def moveShift (m : Nat) (i : Fin 6) : ZMod 3 := digit 3 (moveTwistData[m]?.getD 0) i

def twAt (t : Nat) (i : Fin 6) : ZMod 3 :=
  if i.val < 5 then (digit 3 t i : ZMod 3)
  else -(∑ j : Fin 5, (digit 3 t j : ZMod 3))

theorem tw_sum (t : Nat) : ∑ i : Fin 6, twAt t i = 0 := by
  rw [Fin.sum_univ_castSucc]
  have h (i : Fin 5) : twAt t i.castSucc = (digit 3 t i : ZMod 3) := by
    simp [twAt, i.isLt]
  simp_rw [h]
  simp [twAt, Fin.last]

theorem posAt_inj (p : Fin 120) : Function.Injective (posAt p) := by
  intro i j
  revert i j
  fin_cases p <;> decide +kernel

theorem colorAt_inj (p : Fin 120) : Function.Injective (colorAt p) := by
  intro i j
  revert i j
  fin_cases p <;> decide +kernel

def color (i j : Fin 6) : Fin 5 :=
  (![![0,0,1,2,3,4],![0,0,4,1,2,3],![1,4,0,3,0,2],![2,1,3,0,4,0],
     ![3,2,0,4,0,1],![4,3,2,0,1,0]] : Fin 6 → Fin 6 → Fin 5) i j

def candidate (x i : Fin 6) : Fin 6 :=
  (![![0,1,2,3,4,5],![1,0,3,4,5,2],![2,4,0,5,3,1],
     ![3,5,1,0,2,4],![4,2,5,1,0,3],![5,3,4,2,1,0]] : Fin 6 → Fin 6 → Fin 6) x i

-- All the color classes contain precisely one edge touching each vertex.
theorem color_unique (x i j : Fin 6) (hi : x ≠ i) (hj : x ≠ j)
    (h : color x i = color x j) : i=j := by
  revert x i j
  decide +kernel

theorem candidate_spec (x : Fin 6) (i : Fin 6) :
    candidate x 0 = x ∧ (i ≠ 0 → candidate x i ≠ x ∧ color x (candidate x i) = color 0 i) := by
  revert x i
  decide +kernel

theorem candidate_bad (x : Fin 6) (hx : x ≠ 0) :
    ∃ i j : Fin 6, i ≠ j ∧ color (candidate x i) (candidate x j) ≠ color i j := by
  revert x
  decide +kernel

theorem candidate_zero (i : Fin 6) : candidate 0 i = i := by
  revert i; decide +kernel

theorem pos_color (p : Fin 120) (i j : Fin 6) (h : i ≠ j) :
    color (posAt p i) (posAt p j) = colorAt p (color i j) := by
  revert i j
  fin_cases p <;> decide +kernel

theorem pos_transition (m : Fin 6) (p : Fin 120) (i : Fin 6) :
    posAt (posNext m p) i = moveAt m (posAt p i) := by
  revert p i
  fin_cases m <;> decide +kernel

theorem twist_transition (m : Fin 6) (t : Fin 243) (i : Fin 6) :
    twAt (twistNext m t) (moveAt m i) = twAt t i + moveShift m i := by
  revert t i
  fin_cases m <;> decide +kernel

theorem pos_solved (i : Fin 6) : posAt 0 i = i := by revert i; decide +kernel
theorem color_solved (i : Fin 5) : colorAt 0 i = i := by revert i; decide +kernel
theorem tw_solved (i : Fin 6) : twAt 0 i = 0 := by revert i; decide +kernel

theorem twist_code_inj (a b : Fin 243) (h : twAt a = twAt b) : a=b := by
  have h0 := congrArg ZMod.val (congrFun h (0 : Fin 6))
  have h1 := congrArg ZMod.val (congrFun h (1 : Fin 6))
  have h2 := congrArg ZMod.val (congrFun h (2 : Fin 6))
  have h3 := congrArg ZMod.val (congrFun h (3 : Fin 6))
  have h4 := congrArg ZMod.val (congrFun h (4 : Fin 6))
  norm_num [twAt, digit, ZMod.val_natCast] at h0 h1 h2 h3 h4
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  omega

end RubikRU
