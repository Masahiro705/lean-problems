import Init

/-! Executable Lucas certificates for the primes indexing the input columns.
Each row refers to earlier rows in a shared table. Order is checked only on
the designated input columns, independently of the certificate order. -/

namespace Sigma4

structure PrimeTable where
  size : Nat
  p : Nat → Nat
  a : Nat → Nat
  deps : Nat → List Nat

namespace PrimeTable

/-- Read the exponent from the low end, squaring the base at each step. -/
def residue (m a e : Nat) : Nat :=
  if h : e = 0 then 1 % m else
    let r := residue m (a * a % m) (e / 2)
    if e % 2 = 0 then r else r * a % m
termination_by e
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

def rowOK (t : PrimeTable) (i : Nat) : Bool :=
  let m := t.p i
  let pow := residue m (t.a i)
  let js := t.deps i
  let factors := js.map t.p
  decide (1 < m) && js.all (fun j => decide (j < i)) &&
    (factors.prod == m - 1) && (pow (m - 1) == 1) &&
    factors.all (fun q => pow ((m - 1) / q) != 1)

def check (t : PrimeTable) : Bool :=
  (List.range t.size).all t.rowOK

def checkBases (t : PrimeTable) (n : Nat) (index : Nat → Nat) : Bool :=
  (List.range n).all fun i =>
    decide (index i < t.size) &&
    decide (i + 1 < n → t.p (index i) < t.p (index (i + 1)))

end PrimeTable
end Sigma4
