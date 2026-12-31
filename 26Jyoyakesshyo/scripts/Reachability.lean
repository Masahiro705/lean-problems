import Lean

/-!
Audit the kernel declarations in the built oleans. Read private bodies,
follow values (including opaque values) as well as types, and visit inductive
families, constructors and recursors. No module boundary stops the search.
-/

open Lean

def related (ci : ConstantInfo) : List Name :=
  let deps := ci.getUsedConstantsAsSet.toList
  match ci with
  | .inductInfo i => i.all ++ deps
  | .ctorInfo i => i.induct :: deps
  | .recInfo i => i.rules.foldl (fun acc r =>
      r.ctor :: r.rhs.getUsedConstantsAsSet.toList ++ acc) deps
  | _ => deps

def closure (env : Environment) (roots : List Name) : IO NameSet := do
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    let some info := env.find? n
      | throw <| IO.userError s!"Missing declaration {n}"
    seen := seen.insert n
    todo := related info ++ todo
  return seen

def owner (env : Environment) (n : Name) : IO Name := do
  let some id := env.getModuleIdxFor? n
    | throw <| IO.userError s!"Unknown module for {n}"
  return env.header.moduleNames[id.toNat]!

def main (names : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Jyoya}] {} (level := .private) (leakEnv := true)
  let roots := names.map String.toName
  unless roots == [`Jyoya.Problem1.solution, `Jyoya.Problem2.solution, `Jyoya.Problem3.solution,
      `Jyoya.Problem4.solution, `Jyoya.Problem5.solution, `Jyoya.Problem6.solution] do
    throw <| IO.userError "The audit must cover all six solutions"
  for root in roots do
    let some (.thmInfo _) := env.find? root | throw <| IO.userError s!"Not a theorem: {root}"
    unless (← owner env root) == root.getPrefix do
      throw <| IO.userError s!"Unexpected source module for {root}"
  let allProofs ← closure env roots
  for m in env.header.moduleNames do
    IO.println s!"import\t{m}"
  for n in allProofs.toList do
    let some ci := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
    if ci matches .axiomInfo _ then
      IO.println s!"axiom\t{n}"
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom or missing body {n}"
    IO.println s!"decl\t{← owner env n}\t{n}"
