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
      if (`FiniteCircle).isPrefixOf (← owner env child) then
        todo := (child :: path) :: todo
  throw <| IO.userError s!"Missing body-only route {start} to {goal}"

def main (names : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `FiniteCircle}] {} (level := .private) (leakEnv := true)
  for m in env.header.moduleNames do
    IO.println s!"import\t{m}"
  let roots := names.map String.toName
  let full ← closure env roots
  for (start, goal) in [
      (`FiniteCircle.topological_classification, `FiniteCircle.fence_iff_homotopic),
      (`FiniteCircle.topological_classification, `FiniteCircle.classification),
      (`FiniteCircle.classification, `FiniteCircle.strict_sink),
      (`FiniteCircle.classification, `FiniteCircle.saturated_fence),
      (`FiniteCircle.class_count_closed, `FiniteCircle.code_injective),
      (`FiniteCircle.class_count_closed, `FiniteCircle.code_surjective),
      (`FiniteCircle.five_to_four, `FiniteCircle.general_count),
      (`FiniteCircle.any_space_count, `FiniteCircle.topCoreClasses),
      (`FiniteCircle.winding_comp, `FiniteCircle.period_mul),
      (`FiniteCircle.winding_comp, `FiniteCircle.increment_project),
      (`FiniteCircle.saturated_comp, `FiniteCircle.saturated_formula),
      (`FiniteCircle.Circle.realize_comp, `FiniteCircle.saturated_comp),
      (`FiniteCircle.Circle.realize_comp, `FiniteCircle.winding_comp),
      (`FiniteCircle.CircleModel.encode_comp, `FiniteCircle.topCore_comp),
      (`FiniteCircle.CircleModel.encode_comp, `FiniteCircle.Circle.realize_comp),
      (`FiniteCircle.modelEnd_spec, `FiniteCircle.Circle.symmetry_comp),
      (`FiniteCircle.modelEnd_spec, `FiniteCircle.Circle.realize_comp),
      (`FiniteCircle.modelEnd_spec, `FiniteCircle.Circle.vertex_coord)] do
    let path ← proofPath env start goal
    IO.println s!"proof-path\t{String.intercalate " → " (path.map toString)}"
  for n in full.toList do
    let m ← owner env n
    let some ci := env.find? n | throw <| IO.userError s!"Missing {n}"
    if ci matches .axiomInfo _ then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
    IO.println s!"decl\t{m}\t{n}"
