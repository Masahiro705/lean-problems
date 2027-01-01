import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic

/-! Each die has six equally likely labelled faces, including repeated values.
We use B − A + 6 in [0,12] for each round, so the comparison threshold is 6*n. -/
namespace AntiInductiveDice
open scoped BigOperators

def dieA : Fin 6 → ℕ := ![1,1,4,4,5,6]
def dieB : Fin 6 → ℕ := ![0,1,2,6,6,6]
abbrev Round := Fin 6 × Fin 6
abbrev Game (n : ℕ) := Fin n → Round
def step (r : Round) : ℕ := dieB r.2 + 6 - dieA r.1
def total {n : ℕ} (g : Game n) : ℕ := ∑ i, step (g i)

theorem step_le (r : Round) : step r ≤ 12 := by
  rcases r with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> decide

theorem total_le {n : ℕ} (g : Game n) : total g ≤ 12*n := by
  unfold total
  calc
    (∑ i, step (g i)) ≤ ∑ _ : Fin n, 12 := Finset.sum_le_sum fun i _ => step_le (g i)
    _ = 12*n := by simp [Nat.mul_comm]

def score (n : ℕ) (k : ℕ) : ℤ :=
  if 6*n < k then 1 else if k < 6*n then -1 else 0

def difference (n : ℕ) : ℤ := ∑ g : Game n, score n (total g)

def bin (k : ℕ) : ℕ := ([1,2,4,3,2,2,5,5,6,0,0,6,0] : List ℕ).getD k 0
-- The coefficient formula is for B − A (positive means B wins).

theorem bin_eq (k : ℕ) :
    bin k = (Finset.univ.filter fun r : Round => step r = k).card := by
  by_cases h : k < 13
  · interval_cases k <;> decide
  · have hh : ∀ r : Round, step r ≠ k := fun r he => by
      have := step_le r
      omega
    have hk : 13 ≤ k := by omega
    rw [bin, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hk)]
    simp [hh]

def table : ℕ → List ℕ
  | 0 => [1]
  | n+1 =>
    let prev := table n
    List.ofFn (fun k : Fin (12*(n+1)+1) =>
      ((List.range 13).map fun j =>
        if j ≤ k.val then bin j * prev.getD (k.val-j) 0 else 0).sum)

theorem table_length (n : ℕ) : (table n).length = 12*n+1 := by
  cases n <;> simp [table] <;> omega

def mass (n k : ℕ) : ℕ := (table n).getD k 0

theorem mass_outside {n k : ℕ} (h : 12*n < k) : mass n k = 0 := by
  unfold mass
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [table_length]; omega)]
  rfl

private theorem sum_range_list (f : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

theorem mass_succ (n k : ℕ) (h : k ≤ 12*(n+1)) :
    mass (n+1) k =
      ∑ j ∈ Finset.range 13, if j ≤ k then bin j * mass n (k-j) else 0 := by
  change (List.ofFn (fun j : Fin (12*(n+1)+1) => ((List.range 13).map fun i => if i ≤ j.val then bin i * (table n).getD (j.val-i) 0 else 0).sum)).getD k 0 = _
  have hk : k < 12*(n+1)+1 := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hk]
  simp only [Option.getD_some]
  exact sum_range_list _ _

theorem total_cons {n : ℕ} (r : Round) (g : Game n) :
    total (Fin.cons r g) = step r + total g := by
  simp [total, Fin.sum_univ_succ]

def actualMass (n k : ℕ) : ℕ := ∑ g : Game n, if total g = k then 1 else 0

theorem actualMass_outside {n k : ℕ} (h : 12*n < k) : actualMass n k = 0 := by
  unfold actualMass
  apply Finset.sum_eq_zero
  intro g _
  have := total_le g
  simp only [ite_eq_right_iff]
  omega

theorem actualMass_succ (n k : ℕ) :
    actualMass (n+1) k =
      ∑ j ∈ Finset.range 13, if j ≤ k then bin j * actualMass n (k-j) else 0 := by
  unfold actualMass
  rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Round)).symm _
    (fun rg : Round × Game n => if step rg.1 + total rg.2 = k then 1 else 0)]
  · rw [Fintype.sum_prod_type]
    have hsum : ∀ r : Round, (∑ g : Game n, if step r + total g = k then 1 else 0) =
        if step r ≤ k then ∑ g : Game n, if total g = k-step r then 1 else 0 else 0 := by
      intro r
      by_cases h : step r ≤ k
      · rw [if_pos h]
        apply Finset.sum_congr rfl
        intro g _
        split_ifs <;> try rfl
        all_goals omega
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro g _
        exact if_neg (by omega)
    simp_rw [hsum]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range 13)
      (g := step) (fun r _ => Finset.mem_range.2 (by have := step_le r; omega))]
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = ∑ _r ∈ Finset.univ.filter (fun r : Round => step r = j),
          if j ≤ k then ∑ g : Game n, if total g = k-j then 1 else 0 else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [(Finset.mem_filter.mp hr).2]
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← bin_eq]
        split_ifs <;> simp
  · intro g
    rw [← total_cons]
    have h : Fin.cons ((Fin.consEquiv (fun _ : Fin (n+1) => Round)).symm g).1
        ((Fin.consEquiv (fun _ : Fin (n+1) => Round)).symm g).2 = g :=
      (Fin.consEquiv (fun _ : Fin (n+1) => Round)).apply_symm_apply g
    rw [h]

theorem mass_eq (n k : ℕ) : mass n k = actualMass n k := by
  induction n generalizing k with
  | zero =>
    by_cases h : k = 0
    · subst k; decide
    · rw [mass_outside (by omega), actualMass_outside (by omega)]
  | succ n ih =>
    by_cases h : k ≤ 12*(n+1)
    · rw [mass_succ n k h, actualMass_succ]
      simp_rw [ih]
    · rw [mass_outside (by omega), actualMass_outside (by omega)]

def fastDifference (n : ℕ) : ℤ :=
  let t := table n
  ((List.range (12*n+1)).map fun k => (t.getD k 0 : ℤ) * score n k).sum

theorem fastDifference_eq (n : ℕ) : fastDifference n = difference n := by
  -- group the outcomes by their total
  unfold fastDifference difference
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (12*n+1))
    (g := total) (fun g _ => Finset.mem_range.2 (by have := total_le g; omega))]
  -- list sum and Finset sum
  have bridge (f : ℕ → ℤ) (m : ℕ) : ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j := by
    induction m with
    | zero => simp
    | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp
  rw [bridge]
  apply Finset.sum_congr rfl
  intro k hk
  change (mass n k : ℤ) * score n k = _
  rw [mass_eq, actualMass, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro g _
  split_ifs with h
  · simp [h]
  · simp

end AntiInductiveDice
