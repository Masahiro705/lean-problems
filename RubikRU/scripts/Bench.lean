import RubikRU.Graph

open RubikRU

def rawTwist (t i : Nat) : Nat :=
  if i < 5 then digit 3 t i
  else (3-((digit 3 t 0+digit 3 t 1+digit 3 t 2+digit 3 t 3+digit 3 t 4)%3))%3

def encodeState (p t : Nat) : Nat := Id.run do
  let mut a := 0
  for i in [:6] do
    let j := digit 6 (posData[p]?.getD 0) i
    for k in [:3] do
      a := a + (3*j+(k+rawTwist t j)%3)*32^(3*i+k)
  return a

def stickerTable (m : Nat) : Array Nat := Id.run do
  let mut a := #[]
  for i in [:6] do
    let j := digit 6 (movePosData[m]?.getD 0) i
    let d := digit 3 (moveTwistData[m]?.getD 0) i
    for k in [:3] do a := a.push (3*j+(k+d)%3)
  return a

def stickerStep (g : Array Nat) (x : Nat) : Nat := Id.run do
  let mut v := 0
  for i in [:18] do
    v := v + g[digit 32 x i]! * 32^i
  return v

def stickerBFS (k : Nat) : Std.HashMap Nat Nat := Id.run do
  let moves := (List.range k).toArray.map stickerTable
  let id := encodeState 0 0
  let mut dist := (Std.HashMap.emptyWithCapacity 30000 : Std.HashMap Nat Nat).insert id 0
  let mut queue := #[id]
  let mut head := 0
  while head < queue.size do
    let x := queue[head]!
    head := head+1
    let d := dist[x]!
    for m in moves do
      let y := stickerStep m x
      unless dist.contains y do
        dist := dist.insert y (d+1)
        queue := queue.push y
  return dist

def factoredBFS (k : Nat) : Array Nat := Id.run do
  let ps := (List.range k).toArray.map (fun m => (List.range 120).toArray.map (posNext m))
  let ts := (List.range k).toArray.map (fun m => (List.range 243).toArray.map (twistNext m))
  let mut dist := (Array.replicate 29160 100).set! 0 0
  let mut queue := #[0]
  let mut head := 0
  while head < queue.size do
    let x := queue[head]!
    head := head+1
    let p := x/243
    let t := x%243
    let d := dist[x]!
    for m in [:k] do
      let y := (ps[m]!)[p]! * 243 + (ts[m]!)[t]!
      if dist[y]! == 100 then
        dist := dist.set! y (d+1)
        queue := queue.push y
  return dist

def compare (k : Nat) (a : Std.HashMap Nat Nat) (b : Array Nat) : IO Unit := do
  unless a.size == 29160 && b.size == 29160 do throw (IO.userError "wrong cardinality")
  for p in [:120] do
    for t in [:243] do
      let d := b[p*243+t]!
      unless a[encodeState p t]? == some d && d == distance k p t do
        throw (IO.userError s!"distance mismatch {p},{t}")

def timedOld (k : Nat) : IO (Nat × Std.HashMap Nat Nat) := do
  let start ← IO.monoNanosNow
  let a := stickerBFS k
  unless a.size == 29160 do throw (IO.userError "old BFS incomplete")
  return ((← IO.monoNanosNow)-start,a)

def timedNew (k : Nat) : IO (Nat × Array Nat) := do
  let start ← IO.monoNanosNow
  let a := factoredBFS k
  unless a.size == 29160 do throw (IO.userError "new BFS incomplete")
  return ((← IO.monoNanosNow)-start,a)

def main (args : List String) : IO Unit := do
  let k := args[0]!.toNat!
  let runs := args[1]!.toNat!
  let (_,a) ← timedOld k
  let (_,b) ← timedNew k
  compare k a b
  for i in [:runs] do
    let ((old,a),(new,b)) ← if i%2==0 then do
      let a ← timedOld k
      let b ← timedNew k
      pure (a,b)
    else do
      let b ← timedNew k
      let a ← timedOld k
      pure (a,b)
    compare k a b
    IO.println s!"{k},{i},{old},{new},{a.size},true"
    (← IO.getStdout).flush
