import RubikRU.Graph
namespace RubikRU
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qblock4 (p : Nat) (hl : 80 ≤ p) (hh : p < 100) :
    rowCheck 4 p = true := by
  interval_cases p <;> decide +kernel
end RubikRU
