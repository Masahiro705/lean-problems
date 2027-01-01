import AntiInductiveDice.Finite
import AntiInductiveDice.Integral
namespace AntiInductiveDice
open scoped BigOperators

def sumA {n : ℕ} (g : Game n) : ℕ := ∑ i, dieA (g i).1
def sumB {n : ℕ} (g : Game n) : ℕ := ∑ i, dieB (g i).2

def winsA (n : ℕ) : ℕ := (Finset.univ.filter (fun g : Game n => sumB g < sumA g)).card
def winsB (n : ℕ) : ℕ := (Finset.univ.filter (fun g : Game n => sumA g < sumB g)).card

def probA (n : ℕ) : ℚ := (winsA n : ℚ) / 36^n
def probB (n : ℕ) : ℚ := (winsB n : ℚ) / 36^n

theorem card_game (n : ℕ) : Fintype.card (Game n) = 36^n := by simp [Game, Round]

theorem dieA_le (a : Fin 6) : dieA a ≤ 6 := by fin_cases a <;> decide

theorem total_shift {n : ℕ} (g : Game n) :
    (total g : ℤ) = (sumB g : ℤ) + 6*(n:ℤ) - (sumA g : ℤ) := by
  unfold total sumA sumB
  push_cast
  calc
    _ = ∑ i : Fin n, ((dieB (g i).2 : ℤ) + 6 - (dieA (g i).1 : ℤ)) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold step
      rw [Nat.cast_sub (by have := dieA_le (g i).1; omega)]
      push_cast
      rfl
    _ = _ := by simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_comm]

theorem difference_eq_wins (n : ℕ) :
    difference n = (winsB n : ℤ) - (winsA n : ℤ) := by
  unfold difference winsB winsA
  rw [← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro g _
  have hs := total_shift g
  unfold score
  split_ifs <;> omega

theorem all_rolls (n : ℕ) (hn : 0 < n) :
    (n = 4 → winsB n < winsA n) ∧ (n ≠ 4 → winsA n < winsB n) := by
  by_cases h : n < 32
  · have hs := small n hn h
    rw [difference_eq_wins] at hs
    split_ifs at hs with h4 <;> constructor <;> intro ha <;> omega
  · have hl := large n (by omega)
    rw [difference_eq_wins] at hl
    constructor <;> intro ha <;> omega

/-- The original statement: A is more likely to win if and only if exactly four rolls. -/
theorem only_four (n : ℕ) (hn : 0 < n) :
    probB n < probA n ↔ n = 4 := by
  unfold probA probB
  rw [div_lt_div_iff_of_pos_right (by positivity : 0 < (36:ℚ)^n)]
  constructor
  · intro h
    by_contra h'
    have := (all_rolls n hn).2 h'
    exact (not_lt_of_gt (by exact_mod_cast this : (winsA n : ℚ) < winsB n)) h
  · intro h
    exact_mod_cast (all_rolls n hn).1 h

theorem all_other (n : ℕ) (hn : 0 < n) :
    probA n < probB n ↔ n ≠ 4 := by
  unfold probA probB
  rw [div_lt_div_iff_of_pos_right (by positivity : 0 < (36:ℚ)^n)]
  constructor
  · intro h h'
    have := (all_rolls n hn).1 h'
    exact (not_lt_of_gt (by exact_mod_cast this : (winsB n : ℚ) < winsA n)) h
  · intro h
    exact_mod_cast (all_rolls n hn).2 h

theorem four_difference : difference 4 = -133 := by
  rw [← fasterDifference_eq]
  unfold fasterDifference
  rw [fastTable_eq_row 4 (by decide)]
  decide +kernel

def counted (n : ℕ) (p : ℕ → Bool) : ℕ :=
  let t := fastTable n
  ((List.range (12*n+1)).map fun k => if p k then t.getD k 0 else 0).sum

theorem counted_eq (n : ℕ) (p : ℕ → Bool) :
    counted n p = (Finset.univ.filter (fun g : Game n => p (total g) = true)).card := by
  unfold counted
  have hcard : (∑ g : Game n, if p (total g) = true then (1:ℕ) else 0) = (Finset.univ.filter (fun g : Game n => p (total g) = true)).card := by
    simpa using (Finset.sum_boole (R := ℕ) (fun g : Game n => p (total g) = true) Finset.univ)
  rw [← hcard]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (12*n+1))
    (g := total) (fun g _ => Finset.mem_range.2 (by have := total_le g; omega))]
  have bridge (f : ℕ → ℕ) (m : ℕ) : ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j := by
    induction m with
    | zero => simp
    | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp
  rw [bridge]
  apply Finset.sum_congr rfl
  intro k _
  simp only [fastTable_eq_mass, mass_eq, actualMass]
  rw [Finset.sum_filter]
  by_cases hp : p k = true
  · rw [if_pos hp]
    apply Finset.sum_congr rfl
    intro g _
    by_cases h : total g = k
    · simp [h, hp]
    · simp [h]
  · rw [if_neg hp]
    symm
    apply Finset.sum_eq_zero
    intro g _
    by_cases h : total g = k <;> simp [h, hp]

theorem counted_A (n : ℕ) :
    counted n (fun k => decide (k < 6*n)) = winsA n := by
  rw [counted_eq]
  unfold winsA
  congr 1
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  have := total_shift g
  omega

theorem counted_B (n : ℕ) :
    counted n (fun k => decide (6*n < k)) = winsB n := by
  rw [counted_eq]
  unfold winsB
  congr 1
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  have := total_shift g
  omega

theorem four_winsA : winsA 4 = 789540 := by
  rw [← counted_A, counted, fastTable_eq_row 4 (by decide)]
  decide +kernel

theorem four_winsB : winsB 4 = 789407 := by
  rw [← counted_B, counted, fastTable_eq_row 4 (by decide)]
  decide +kernel

def ties (n : ℕ) : ℕ := (Finset.univ.filter (fun g : Game n => sumA g = sumB g)).card

theorem counted_Tie (n : ℕ) :
    counted n (fun k => decide (k = 6*n)) = ties n := by
  rw [counted_eq]
  unfold ties
  congr 1
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  have := total_shift g
  omega

theorem four_ties : ties 4 = 100669 := by
  rw [← counted_Tie, counted, fastTable_eq_row 4 (by decide)]
  decide +kernel

end AntiInductiveDice
