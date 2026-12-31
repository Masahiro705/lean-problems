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
  let general := names.contains "GaussSecond.ClassicalProof.quadratic_reciprocity"
  let entry := if general then `GaussSecond.Classical else `GaussSecond
  let mainName := if general then `GaussSecond.ClassicalProof.quadratic_reciprocity
    else `GaussSecond.quadratic_reciprocity
  let env ← importModules #[{module := entry}] {} (level := .private) (leakEnv := true)
  let roots := names.map String.toName
  unless roots.contains mainName do
    throw <| IO.userError "Missing main proof root"
  for m in env.header.moduleNames do
    IO.println s!"import\t{m}"
  -- Positive control for reachability and negative control for the audit.
  -- The actual proofs have no dependency on either declaration.
  let control ← closure env [`legendreSym.at_neg]
  unless control.contains `legendreSym.at_neg_one do
    throw <| IO.userError "Failed to recover a known indirect dependency"
  IO.println "control\tlegendreSym.at_neg\tlegendreSym.at_neg_one"
  let mainProof ← closure env [mainName]
  let allProofs ← closure env roots
  for n in allProofs.toList do
    let m ← owner env n
    let some ci := env.find? n | throw <| IO.userError s!"Missing {n}"
    if ci matches .axiomInfo _ then
      IO.println s!"axiom\t{n}"
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom or missing body {n}"
    let label := if mainProof.contains n then "main" else "other"
    IO.println s!"{label}\t{m}\t{n}"
    -- Export actual edges, including private intermediate proofs. For theorem
    -- parents use their *bodies only* so a type mentioning a lemma is insufficient.
    if general && (`GaussSecond).isPrefixOf m then
      let outgoing := match ci.value? (allowOpaque := true) with
        | some value => value.getUsedConstantsAsSet.toList
        | none => []
      for child in outgoing do
        if (`GaussSecond).isPrefixOf (← owner env child) then
          IO.println s!"edge\t{n}\t{child}"
