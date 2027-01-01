import AntiInductiveDice.Rows
namespace AntiInductiveDice
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small (n : ℕ) (h0 : 0 < n) (h1 : n < 32) :
    (if n = 4 then difference n < 0 else 0 < difference n) := by
  rw [← fasterDifference_eq]
  unfold fasterDifference
  rw [fastTable_eq_row n h1]
  interval_cases n <;> decide +kernel

end AntiInductiveDice
