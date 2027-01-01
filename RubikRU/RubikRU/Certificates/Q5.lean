import RubikRU.Graph
namespace RubikRU
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qblock5 (p : Nat) (hl : 100 ≤ p) (hh : p < 120) :
    rowCheck 4 p = true := by
  interval_cases p <;> decide +kernel
end RubikRU
