import S4Lean.Core

/-! # A total reader for the certificate

Indices are made well-typed before checking. The soundness proof applies
to any strings, irrespective of how they were produced. The format uses
32-bit words stored as five printable base-85 digits in little-endian order.
-/

namespace Sigma4.Packed

private abbrev Reader := Nat → Nat

private def read (xs : Array ByteArray) : Reader := fun i =>
  let chunk := i / 4194304
  if h : chunk < xs.size then
    let bytes := xs[chunk]
    let digit := fun k =>
      let j := i % 4194304 * 5 + k
      if h : j < bytes.size then bytes[j].toNat - 33 else 0
    digit 0 + 85 * (digit 1 + 85 * (digit 2 + 85 * (digit 3 + 85 * digit 4)))
  else 0

private def primes (p : Reader) (n : Nat) : PrimeTable :=
  let addr := fun i => n + 1 + i * 5
  { size := p 0
    p := fun i => p (addr i) + 2^32 * p (addr i + 1)
    a := fun i => p (addr i + 2)
    deps := fun i => List.ofFn fun k : Fin (p (addr i + 4)) =>
      p (p (addr i + 3) + k.val) }

private def wrap (n a : Nat) : Fin (n+1) := ⟨a % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- Each variable uses six words. Each row has four header words, then
four words per occurrence. The fourth header word points to that list. -/
def unpack (a p : Nat → Nat) (n r g u : Nat) : Witness (n+1) (r+1) (g+1) (u+1) :=
  let var := fun i => 4 + i * 6
  let head := fun q => var (n+1) + (r+1) + 4*q
  let addr := fun q k => a (head q + 3) + 4*k
  let entry := fun q k => wrap n (a (addr q k))
  let res := fun v => g+1+v
  let num := Sum.elim (fun j : Fin (g+1) => j.val) (fun v : Fin (u+1) => res v.val)
  let toRow := fun q => if q ≤ g then Sum.inl (wrap g q) else Sum.inr (wrap u (q-(g+1)))
  let children := fun j => a (head j + 1) - 2
  let layout : Layout (n+1) (r+1) (g+1) := {
    t := fun j => children j.val + 1
    root := fun i => wrap n (a (var (n+1) + i.val))
    parent := fun j => entry j.val 0
    child := fun j k => entry j.val (k.val + 1)
    level := fun i => a (var i.val)
    color := fun i => a (var i.val + 1)
    origin := fun i =>
      let tag := a (var i.val + 2)
      if tag ≤ r then .inl (wrap r tag)
      else
        let j := wrap g (tag - (r+1))
        .inr ⟨j, wrap (children j.val) (a (var i.val + 3) - 1)⟩ }
  { layout
    d := fun v => a (head (res v.val) + 1) - 1 + 1
    pos := fun _ => Nat.succ_pos _
    row := fun v k => entry (res v.val) k.val
    lo := fun v k => a (addr (res v.val) k.val + 2)
    hi := fun v k => a (addr (res v.val) k.val + 3)
    primes := primes p (n+1)
    index := fun i => p (i+1)
    label := fun q => a (head (num q)) + 2^32 * a (head (num q) + 2)
    width := fun i => a (var i.val + 4)
    forward := fun i k =>
      let ptr := a (var i.val + 5) + 2*k.val
      (toRow (a ptr), a (ptr+1))
    back := fun q k => a (addr (num q) k + 1) }

def checkText (matrix cert : Array String) : Bool :=
  let a := read (matrix.map String.toUTF8)
  let p := read (cert.map String.toUTF8)
  (unpack a p (a 0 - 1) (a 1 - 1) (a 2 - 1) (a 3 - 1)).verify

end Sigma4.Packed
