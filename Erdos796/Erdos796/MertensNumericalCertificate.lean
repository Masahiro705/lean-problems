module

public import Lean

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos796.MertensNumericalCertificate

def S : Nat := 10^15

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

def harmonicFloor (n : Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc + S / (i+1)) 0

def harmonicCeil (n : Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc + ceilDiv S (i+1)) 0

def boundedPrimeTest (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range 44).all (fun k => decide (k+2 ≥ p ∨ p % (k+2) ≠ 0))

def primes : List Nat := (List.range 2049).filter boundedPrimeTest

def correctionFloor : Nat :=
  primes.foldl (fun acc p =>
    acc + (List.range 19).foldl (fun acc k => acc + S / ((k+2)*p^(k+2))) 0) 0

def correctionCeilBaseFor (K : Nat) : Nat :=
  primes.foldl (fun acc p =>
    acc + ((List.range (K-1)).foldl (fun acc k => acc + ceilDiv S ((k+2)*p^(k+2))) 0 +
      ceilDiv S ((K+1)*p^K*(p-1)))) 0

def correctionCeilFor (K : Nat) : Nat := correctionCeilBaseFor K + ceilDiv S (2*2048)

def correctionCeil : Nat := correctionCeilFor 20

-- Integer evaluation; MertensNumerics proves the primality equivalence and
-- connects these results to the analytic bounds.
theorem harmonic_floor : harmonicFloor 4096 = 8895103896964326 := by decide +kernel
theorem harmonic_ceil : harmonicCeil 4096 = 8895103896968381 := by decide +kernel
theorem prime_count : primes.length = 309 := by decide +kernel
theorem corr_floor : correctionFloor = 315689981221759 := by decide +kernel
theorem corr_ceil : correctionCeil = 315934167272819 := by decide +kernel

end Erdos796.MertensNumericalCertificate
