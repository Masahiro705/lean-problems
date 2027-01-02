import TriangleData.Exact
open TriangleData.Exact
structure Input where
  a : ℚ
  b : ℚ
  c : ℚ
  p : ℚ
  q : ℚ
  r : ℚ

def mkInput (i : Nat) : Input := Id.run do
  let a : ℚ := (i % 36 + 1 : Nat)
  let b : ℚ := (i / 36 % 36 + 1 : Nat)
  let c : ℚ := (i / 1296 % 36 + 1 : Nat)
  let scale : ℚ := ((i % 31 + 1 : Nat) : ℚ) / ((i % 29 + 1 : Nat) : ℚ)
  let a := scale*a
  let b := scale*b
  let c := scale*c
  let p := U a b c/(2*b*c)
  let q := U b c a/(2*c*a)
  let r := U c a b/(2*a*b)
  return ⟨a,b,c,if i % 5 = 0 then p + 1/101 else p,q,r⟩

def run (f : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → Bool) (inputs : Array Input) : Nat :=
  inputs.foldl (fun n i => if f i.a i.b i.c i.p i.q i.r then n+1 else n) 0

def main : IO Unit := do
  let inputs := (Array.range 46656).map mkInput
  for i in inputs do
    unless check i.a i.b i.c i.p i.q i.r = reference i.a i.b i.c i.p i.q i.r && checkInt i.a i.b i.c i.p i.q i.r = reference i.a i.b i.c i.p i.q i.r do
      throw (IO.userError "checker mismatch")
  for j in [:7] do
    for mode in (if j % 2 = 0 then [0,1,2] else [2,1,0]) do
      let start ← IO.monoNanosNow
      let n := run (if mode == 0 then reference else if mode == 1 then check else checkInt) inputs
      let stop ← IO.monoNanosNow
      IO.println s!"{j},{mode},{n},{stop-start}"
