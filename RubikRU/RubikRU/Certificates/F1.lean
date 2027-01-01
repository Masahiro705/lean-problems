import RubikRU.Graph
namespace RubikRU
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fblock1 (p : Nat) (hl : 20 ≤ p) (hh : p < 40) :
    rowCheck 6 p = true := by
  interval_cases p <;> decide +kernel
end RubikRU
