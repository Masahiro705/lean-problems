import S4Lean.Base

/-! Integer tests for the weighted certificate. The entries in the weight
table are just hints. Their pointwise lower bound is checked once. -/

namespace Sigma4

def penalty (d a j : Nat) : Nat := a * ((2*j-d)+(d-2*j))^2

def spanTest (d : Nat) (color lo hi : Fin d → Nat) : Bool :=
  (every d fun k => if h : k.val + 1 < d then decide (color k ≤ color ⟨k.val + 1, h⟩) else true) &&
  (every d fun k =>
    decide (lo k ≤ k.val ∧ k.val < hi k) &&
    (if h : 0 < lo k ∧ lo k - 1 < d then decide (color ⟨lo k - 1, h.2⟩ < color k) else true) &&
    (if h : hi k < d then decide (color k < color ⟨hi k, h⟩) else true))

def weight (table : Nat → Nat) (k : Nat) : Nat :=
  if k < 24 * 4096 then table k else 1

def tableOK (table : Nat → Nat) : Bool :=
  every (24 * 4096) fun k =>
    decide (2 ^ (24 * 4096) ≤ (table k.val) ^ 4096 * 2 ^ k.val)

def maskCount (t : Nat) : Nat :=
  ((1 + (t+1)%2) * chooseFast (t+1) ((t+1)/2)) / 2

structure Witness (n r g u : Nat) where
  shape : Shape n r g
  d : Fin u → Nat
  dpos : ∀ v, 0 < d v
  row : ∀ v, Fin (d v) → Fin n
  lo : ∀ v, Fin (d v) → Nat
  hi : ∀ v, Fin (d v) → Nat
  hint : Fin u → Nat
  table : Nat → Nat
  primes : PrimeTable
  index : Nat → Nat
  label : Fin g ⊕ Fin u → Nat
  width : Fin n → Nat
  forward : ∀ i, Fin (width i) → (Fin g ⊕ Fin u) × Nat
  back : Fin g ⊕ Fin u → Nat → Nat

namespace Witness
variable {n r g u : Nat} (w : Witness n r g u)

/-- Only the choice of slope uses the hint. The proof charges the sum of the
checked interval lengths, even when the hint is inaccurate. -/
def slope (v : Fin u) : Nat :=
  let Q := w.hint v
  (2955 + Q/2) / Q

def bound (v : Fin u) : Nat :=
  w.slope v * total (w.d v) (fun k => w.hi v k - w.lo v k)

def mass (v : Fin u) : Nat :=
  let a := w.slope v
  total (w.d v + 1) (fun j => weight w.table (penalty (w.d v) a j.val))

/-- C = 72878 rounds the mean cost up in units of 4096.
The output mass must fit inside 2^D times the forest input count. -/
def checkPrice : Bool :=
  tableOK w.table &&
  (every u fun v => spanTest (w.d v) (w.shape.color ∘ w.row v) (w.lo v) (w.hi v)) &&
  decide (total u w.bound < 72878 * 4096) &&
  decide (2352610 + 72878 = u * 24) &&
  decide (productN g (fun j => 1 + (w.shape.t j+1)%2) * productN u w.mass ≤
    2^r * productN g (fun j => maskCount (w.shape.t j)) * 2^2352610)

end Witness
end Sigma4
