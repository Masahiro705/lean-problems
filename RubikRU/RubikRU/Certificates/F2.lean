import RubikRU.Graph
namespace RubikRU
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fblock2 (p : Nat) (hl : 40 ≤ p) (hh : p < 60) :
    rowCheck 6 p = true := by
  interval_cases p <;> decide +kernel
end RubikRU
