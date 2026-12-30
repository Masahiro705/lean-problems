import Lean

/-!
Inspect the compiled proof, including private theorem bodies. An import path alone
does not count as evidence of use. Walk both types and values starting from FLT,
including inductive constructors and recursors as in Lean's constant collector.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `FLT}] {} (level := .private) (leakEnv := true)
  let modules := env.header.moduleNames.filter ((`FLT).isPrefixOf ·)
  if modules.contains `FLT.Optimality then
    throw <| IO.userError "The auxiliary optimality proof entered the FLT import closure."
  let mut seen : NameSet := {}
  let mut used : NameMap Nat := {}
  let mut todo := [`fermatLastTheorem]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    let some id := env.getModuleIdxFor? n
      | throw <| IO.userError s!"Unknown declaration {n}"
    let m := env.header.moduleNames[id.toNat]!
    if !(`FLT).isPrefixOf m then continue
    let some info := env.find? n
      | throw <| IO.userError s!"Missing declaration {n}"
    if info matches .axiomInfo _ then
      throw <| IO.userError s!"Unexpected axiom or missing proof body for {n}"
    seen := seen.insert n
    used := used.insert m (used.getD m 0 + 1)
    todo := info.getUsedConstantsAsSet.toList ++ todo
  let mut missing := #[]
  let mut total := 0
  for m in modules.qsort Name.quickLt do
    if (`FLT.ATG).isPrefixOf m then total := total + 1
    let count := used.getD m 0
    IO.println s!"{m}\t{count}"
    if count == 0 then missing := missing.push m
  unless missing.isEmpty do
    throw <| IO.userError s!"Imported modules absent from the proof term: {missing}"
  IO.println s!"FLT reaches {seen.toList.length} local declarations across {modules.size} modules, including {total} ATG modules."
