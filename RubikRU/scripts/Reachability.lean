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

/-- The body-only chain is separate from the overall type-and-body closure. -/
def proofPath (env : Environment) (start goal : Name) : IO (List Name) := do
  let mut seen : NameSet := {}
  let mut todo : List (List Name) := [[start]]
  while !todo.isEmpty do
    let path := todo.head!
    todo := todo.tail!
    let n := path.head!
    if n == goal then return path.reverse
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw <| IO.userError s!"Missing {n}"
    let some v := ci.value? (allowOpaque := true) | continue
    for child in v.getUsedConstantsAsSet.toList do
      if (`RubikRU).isPrefixOf (← owner env child) then
        todo := (child :: path) :: todo
  throw <| IO.userError s!"Missing body-only route {start} to {goal}"

def main (names : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `RubikRU}] {} (level := .private) (leakEnv := true)
  for m in env.header.moduleNames do
    IO.println s!"import\t{m}"
  let roots := names.map String.toName
  let full ← closure env roots
  for (start, goal) in [
      (`RubikRU.canonical_structure, `RubikRU.color_hom_injective),
      (`RubikRU.canonical_structure, `RubikRU.twistIndex_bij),
      (`RubikRU.sticker_group_card, `RubikRU.generated_eq_top),
      (`RubikRU.structural_generated_eq_top, `RubikRU.twist_word),
      (`RubikRU.structural_generated_eq_top, `RubikRU.position_two_transitive),
      (`RubikRU.sticker_qtm_diameter, `RubikRU.qblock0),
      (`RubikRU.sticker_ftm_diameter, `RubikRU.fblock5),
      (`RubikRU.sticker_qtm_diameter, `RubikRU.step_group),
      (`RubikRU.full_group_card, `RubikRU.pure_edge_corner),
      (`RubikRU.full_group_card, `RubikRU.pure_edge_action),
      (`RubikRU.full_group_card, `RubikRU.structural_generated_eq_top),
      (`RubikRU.full_group_card, `RubikRU.edge_projection_top),
      (`RubikRU.qSolve_optimal, `RubikRU.solveFuel_correct)] do
    let path ← proofPath env start goal
    IO.println s!"proof-path\t{String.intercalate " → " (path.map toString)}"
  for root in [`RubikRU.structural_generated_eq_top, `RubikRU.full_group_card] do
    let deps ← closure env [root]
    for n in deps.toList do
      if [`RubikRU.qData, `RubikRU.fData, `RubikRU.distance, `RubikRU.label, `RubikRU.cellCheck,
          `RubikRU.qrows, `RubikRU.frows, `RubikRU.all_states_reachable,
          `RubikRU.generated_eq_top].contains n ||
          ((`RubikRU.Certificates).isPrefixOf (← owner env n) && n != `RubikRU.state_card) then
        throw <| IO.userError s!"{root} unexpectedly depends on metric certificate: {n}"
    IO.println s!"independent\t{root}\t{deps.size}"
  for n in full.toList do
    let m ← owner env n
    let some ci := env.find? n | throw <| IO.userError s!"Missing {n}"
    if ci matches .axiomInfo _ then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
    IO.println s!"decl\t{m}\t{n}"
