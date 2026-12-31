import S4Lean.LucasTest

/-! # Executable certificate

All tests on the two arrays are pure Lean. A numerical entry is only a hint
until the relevant property is checked. In particular, none of the analytic
estimates are supplied by the encoder. -/

namespace Sigma4

@[inline] def every (n : Nat) (f : Fin n → Bool) : Bool :=
  Fin.foldr n (fun k rest => rest && f k) true

@[inline] def total (n : Nat) (f : Fin n → Nat) : Nat :=
  Fin.foldr n (fun k rest => f k + rest) 0

@[inline] def multiply (n : Nat) (f : Fin n → Nat) : Nat :=
  Fin.foldr n (fun k rest => f k * rest) 1

def factorial (n : Nat) := multiply n (fun i => i.val + 1)

def masks (t : Nat) :=
  let d := t + 1
  let k := d / 2
  (1 + d % 2) * (factorial d / (factorial k * factorial (d-k))) / 2

/-- The children of the selected rows and the roots together cover the inputs.
An origin is supplied for each input, with the child position numbered from 1. -/
structure Layout (n r g : Nat) where
  t : Fin g → Nat
  root : Fin r → Fin n
  parent : Fin g → Fin n
  child : ∀ j, Fin (t j) → Fin n
  level : Fin n → Nat
  color : Fin n → Nat
  origin : Fin n → Fin r ⊕ (Σ j, Fin (t j))

namespace Layout
variable {n r g : Nat} (s : Layout n r g)

def valid : Bool :=
  decide (n = r + total g s.t) &&
  (every n fun i => (match s.origin i with
    | .inl l => s.root l
    | .inr e => s.child e.1 e.2) == i) &&
  (every g fun j => every (s.t j) fun k =>
    let p := s.parent j
    let c := s.child j k
    decide (s.level p < s.level c) && (s.color p == s.color c))

/-- Squared error in units of 1/9. A child in a triple has a predictor
given by the already recorded central count of that triple. -/
def charge (i : Fin n) : Nat :=
  match s.origin i with
  | .inl _ => 9
  | .inr e => if s.t e.1 = 2 then 8 else 9

end Layout

def spans (d : Nat) (color lo hi : Fin d → Nat) : Bool :=
  (every d fun k => if h : k.val + 1 < d then decide (color k ≤ color ⟨k.val + 1, h⟩) else true) &&
  (every d fun k =>
    decide (lo k ≤ k.val ∧ k.val < hi k) &&
    (if h : 0 < lo k ∧ lo k - 1 < d then decide (color ⟨lo k - 1, h.2⟩ < color k) else true) &&
    (if h : hi k < d then decide (color k < color ⟨hi k, h⟩) else true))

structure Witness (n r g u : Nat) where
  layout : Layout n r g
  d : Fin u → Nat
  pos : ∀ v, 0 < d v
  row : ∀ v, Fin (d v) → Fin n
  lo : ∀ v, Fin (d v) → Nat
  hi : ∀ v, Fin (d v) → Nat
  primes : PrimeTable
  index : Nat → Nat
  label : Fin g ⊕ Fin u → Nat
  width : Fin n → Nat
  forward : ∀ i, Fin (width i) → (Fin g ⊕ Fin u) × Nat
  back : Fin g ⊕ Fin u → Nat → Nat

namespace Witness
variable {n r g u : Nat} (w : Witness n r g u)

/-- The denominator 900 comes from the Gaussian constant 427/100 and
the squared rescaling by 3. The lower cutoff on the variance is 3. -/
def budget (v : Fin u) : Nat :=
  max 27 (total (w.d v) fun k => (w.hi v k - w.lo v k) * w.layout.charge (w.row v k))

def gap : Bool :=
  (every u fun v => spans (w.d v) (w.layout.color ∘ w.row v) (w.lo v) (w.hi v)) &&
  decide ((multiply g (fun j => 1 + (w.layout.t j+1)%2))^2 * 427^u * multiply u w.budget <
    (2^r * multiply g (fun j => masks (w.layout.t j)))^2 * 900^u)

def degree : Fin g ⊕ Fin u → Nat := Sum.elim (fun j => w.layout.t j + 1) w.d

def input : ∀ q, Fin (w.degree q) → Fin n
  | .inl j => fun k => Fin.cases (w.layout.parent j) (w.layout.child j) k
  | .inr v => w.row v

def slot (x : Σ i, Fin (w.width i)) : Σ q, Fin (w.degree q) :=
  let (q,k) := w.forward x.1 x.2
  ⟨q, ⟨k % w.degree q, Nat.mod_lt _ (by
    cases q with
    | inl _ => exact Nat.succ_pos _
    | inr v => exact w.pos v)⟩⟩

abbrev prime (i : Fin n) := w.primes.p (w.index i.val)

def incidences : Bool :=
  decide (total n w.width =
    total g (fun j => w.degree (.inl j)) + total u (fun v => w.degree (.inr v))) &&
  (every n fun i =>
    (w.prime i ^ 4 + 1 == multiply (w.width i) (fun k => w.label (w.slot ⟨i,k⟩).1)) &&
    (every (w.width i) fun k =>
      let a := w.slot ⟨i,k⟩
      (w.input a.1 a.2 == i) && (w.back a.1 a.2.val == k.val)))

def verify : Bool :=
  w.layout.valid && w.gap && w.incidences && w.primes.checkBases n w.index && w.primes.check

end Witness
end Sigma4
