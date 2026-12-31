import Init

/-! Integer masses for a count of d bits. The heuristic for choosing them is
a linear interpolation of consecutive powers of two. Only the inequalities in
`quadraticCheck` enter the proof. This file uses no real arithmetic. -/
namespace Sigma4

def slope (d : Nat) := (185 + d / 2) / d

def penalty (d j : Nat) := slope d * ((2 * j - d) + (d - 2 * j)) ^ 2

def shift (d : Nat) := slope d * d ^ 2 / 256

def mass (d : Nat) (j : Fin (d + 1)) : Nat :=
  let k := penalty d j.val
  (512 - k % 256) * 2 ^ (shift d - k / 256)

/-- The table is built once. The untrusted guess for the price is checked
for each possible value of the count, including the two endpoints. -/
def quadraticCheck (d c : Nat) : Bool :=
  let z := Fin.foldr (d + 1) (fun j acc => mass d j + acc) 0
  let lhs := z ^ 256 * 2 ^ (slope d * d)
  Fin.foldr (d + 1) (fun j acc => acc &&
    (decide (0 < mass d j) &&
     decide (lhs ≤ mass d j ^ 256 * 2 ^ (c + penalty d j.val)))) true

def entry (d : Nat) : Option Nat :=
  let z := Fin.foldr (d + 1) (fun j acc => mass d j + acc) 0
  let c := (z ^ 256 - 1).log2 + 1 + slope d * d - 256 * (shift d + 9)
  if quadraticCheck d c then some c else none

def charges := (Array.range 193).map entry

def cached (d : Nat) : Option Nat := charges[d]?.getD none

def quadraticTest (d c : Nat) := decide (d < 193) && (cached d == some c)

end Sigma4
