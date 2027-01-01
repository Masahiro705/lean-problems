import Gamma796.EnvelopePrimes
open Erdos796

/-- Executable regression only; the universal theorem connecting this
algorithm to the reference is checked separately by the proof audit. -/
def cases : List (Nat × Rat) :=
  [(0,-1),(1,0),(4,0),(5,0),(6,1/6),(8,1/6),(9,17/72),(10,4/15),(12,4/15),(14,4/15),(16,19/60)]

def main (args : List String) : IO Unit := do
  let maxJ := args.head?.getD "9" |>.toNat!
  for (J,expected) in cases do
    if J ≤ maxJ then
      let t ← IO.monoNanosNow
      let value := Envelope.fastOptimum J
      unless value == expected do
        throw (IO.userError s!"cutoff {J}: {value} != {expected}")
      IO.println s!"J={J}, exact evaluator={value}, ns={(← IO.monoNanosNow)-t}"
      (← IO.getStdout).flush
