module

public import Gamma796.Exact
public import Gamma796.Fast
public import Gamma796.EnvelopePrimes

@[expose] public section

/-! Regression tests for indexing, ordering, the diagonal and signed tails. -/

namespace Erdos796.Tests
open FiniteCertificate

def allAtFour (j : ℕ) : Finset ℕ := if j = 4 then {1,2,4} else ∅

-- (1,4), (2,2), (4,1) give three representations, all from one fibre.
example : ¬ Valid 4 allAtFour := by decide +kernel
example : checkBlocks [(4, [1,2,4])] = false := by decide +kernel

-- Both sets can pass the diagonal check but fail their cross check.
example : checkBlocks [(3, [1,2,3])] = true := by decide +kernel
example : checkBlocks [(6, [2,3,6])] = true := by decide +kernel
example : checkBlocks [(3, [1,2,3]), (6, [2,3,6])] = false := by decide +kernel

-- Reversing the input order or tying the cutoff cannot hide a collision.
example : checkBlocks [(6, [2,3,6]), (3, [1,2,3])] = false := by decide +kernel
example : checkBlocks [(6, [1,2,3]), (6, [2,3,6])] = false := by decide +kernel

-- At cutoff zero the forced empty fibre has excess -1.
example : verify 0 (fun _ => ∅) (-1) = true := by decide +kernel
example : verify 0 (fun _ => {1}) 0 = false := by decide +kernel

-- A wrong rational score cannot pass even with a valid family.
example : verify 3 (fiber [(3, [1,2,3])]) 0 = true := by decide +kernel
example : verify 3 (fiber [(3, [1,2,3])]) (1/3) = false := by decide +kernel

-- Exhaustive optimization is intended as a reference implementation.
example : Enumeration.optimum 3 = 0 := by decide +kernel

-- Reference computation plus the theorem connecting the two implementations.
example : Envelope.fastOptimum 3 = 0 := by
  rw [Envelope.fastOptimum_eq]
  decide +kernel

example : FiniteCertificate.fastPair {1,2,4} {1,2,4} = false := by
  rw [← Bool.not_eq_true, FiniteCertificate.fastPair_iff]
  decide +kernel
example : FiniteCertificate.fastPair {1,2,3} {1,2,3} = true := by
  rw [FiniteCertificate.fastPair_iff]
  decide +kernel

end Erdos796.Tests
