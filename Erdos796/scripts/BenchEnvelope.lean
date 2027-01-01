import Gamma796.EnvelopePrimes

open Erdos796

def timed (f : Nat → Rat) (J : Nat) (expected : Rat) : IO Nat := do
  let t ← IO.monoNanosNow
  let value := f J
  unless value == expected do
    throw (IO.userError s!"unexpected value {value}, wanted {expected}")
  return (← IO.monoNanosNow) - t

def main (args : List String) : IO Unit := do
  let J := args[0]!.toNat!
  let runs := args[1]!.toNat!
  let expected := Envelope.fastOptimum J
  unless Enumeration.optimum J == expected do
    throw (IO.userError "old and new values differ")
  -- Warm both exact evaluators before the alternating runs.
  let _ ← timed Enumeration.optimum J expected
  let _ ← timed Envelope.fastOptimum J expected
  for i in [:runs] do
    let (old, new) ← if i % 2 == 0 then do
      let a ← timed Enumeration.optimum J expected
      let b ← timed Envelope.fastOptimum J expected
      pure (a,b)
    else do
      let b ← timed Envelope.fastOptimum J expected
      let a ← timed Enumeration.optimum J expected
      pure (a,b)
    IO.println s!"{J},{i},{old},{new},{expected}"
    (← IO.getStdout).flush
