import AntiInductiveDice.Core

namespace AntiInductiveDice

def addLists : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x+y)::addLists xs ys

theorem getD_addLists (xs ys : List ℕ) (k : ℕ) :
    (addLists xs ys).getD k 0 = xs.getD k 0 + ys.getD k 0 := by
  induction xs generalizing ys k with
  | nil => simp [addLists]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addLists]
    | cons y ys =>
      cases k with
      | zero => rfl
      | succ k => simpa [addLists, List.getD] using ih ys k

theorem getD_map_mul (l : List ℕ) (a k : ℕ) :
    (l.map (a*·)).getD k 0 = a*l.getD k 0 := by
  induction l generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => simpa [List.getD] using ih k

theorem getD_shift (l : List ℕ) (j k : ℕ) :
    (List.replicate j 0 ++ l).getD k 0 = if j ≤ k then l.getD (k-j) 0 else 0 := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    cases k with
    | zero => simp [List.replicate_succ, List.getD]
    | succ k => simpa [List.replicate_succ, List.getD] using ih k

def shifted (a j : ℕ) (l : List ℕ) : List ℕ := List.replicate j 0 ++ l.map (a*·)

def convolve (l : List ℕ) : List ℕ :=
  addLists (shifted 1 0 l)
  (addLists (shifted 2 1 l)
  (addLists (shifted 4 2 l)
  (addLists (shifted 3 3 l)
  (addLists (shifted 2 4 l)
  (addLists (shifted 2 5 l)
  (addLists (shifted 5 6 l)
  (addLists (shifted 5 7 l)
  (addLists (shifted 6 8 l)
  (shifted 6 11 l)))))))))

theorem getD_convolve (l : List ℕ) (k : ℕ) :
    (convolve l).getD k 0 =
      ∑ j ∈ Finset.range 13, if j ≤ k then bin j*l.getD (k-j) 0 else 0 := by
  simp only [convolve, getD_addLists, shifted, getD_shift, getD_map_mul]
  simp [Finset.sum_range_succ, bin, List.getD] <;> ac_rfl

def fastTable : ℕ → List ℕ
  | 0 => [1]
  | n+1 => convolve (fastTable n)

theorem length_addLists (xs ys : List ℕ) :
    (addLists xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [addLists]
  | cons x xs ih =>
    cases ys
    · simp [addLists]
    · simp [addLists, ih, Nat.succ_eq_add_one, max_add_add_right]

theorem fastTable_length (n : ℕ) : (fastTable n).length = 11*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [fastTable, convolve, length_addLists, shifted, ih]
    omega

theorem fastTable_eq_mass (n k : ℕ) : (fastTable n).getD k 0 = mass n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    by_cases hk : k ≤ 12*(n+1)
    · rw [fastTable, getD_convolve, mass_succ n k hk]
      simp_rw [ih]
    · rw [mass_outside (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [fastTable_length]; omega)]
      rfl

def fasterDifference (n : ℕ) : ℤ :=
  let t := fastTable n
  ((List.range (12*n+1)).map fun k => (t.getD k 0 : ℤ) * score n k).sum

theorem fasterDifference_eq (n : ℕ) : fasterDifference n = difference n := by
  rw [← fastDifference_eq]
  unfold fasterDifference fastDifference
  simp_rw [fastTable_eq_mass, mass]

end AntiInductiveDice
