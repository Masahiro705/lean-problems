import AntiInductiveDice.Fast
open AntiInductiveDice

def timed (f : Nat → Int) (n : Nat) (expected : Int) : IO Nat := do
  let start ← IO.monoNanosNow
  let v := f n
  unless v == expected do throw (IO.userError "incorrect comparison")
  return (← IO.monoNanosNow) - start

def main (args : List String) : IO Unit := do
  let n := args[0]!.toNat!
  let runs := args[1]!.toNat!
  let expected := fasterDifference n
  let _ ← timed fastDifference n expected
  let _ ← timed fasterDifference n expected
  for i in [:runs] do
    let (old, new) ← if i % 2 == 0 then do
      let a ← timed fastDifference n expected
      let b ← timed fasterDifference n expected
      pure (a,b)
    else do
      let b ← timed fasterDifference n expected
      let a ← timed fastDifference n expected
      pure (a,b)
    IO.println s!"{n},{i},{old},{new},{expected}"
