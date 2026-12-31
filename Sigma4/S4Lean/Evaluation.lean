import S4Lean.Decode
import Certificate.Data

namespace Sigma4

/- The only native evaluation. The implication from this Boolean to the
divisor-sum theorem is proved separately, for arbitrary input strings. -/
set_option maxHeartbeats 0 in
theorem checked : Packed.checkText Certificate.matrix Certificate.primes = true := by
  native_decide

#print axioms checked
end Sigma4
