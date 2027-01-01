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
      if (`GaussFourth).isPrefixOf (← owner env child) then
        todo := (child :: path) :: todo
  throw <| IO.userError s!"Missing body-only route {start} to {goal}"

def main (names : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `GaussFourth}] {} (level := .private) (leakEnv := true)
  for m in env.header.moduleNames do
    IO.println s!"import\t{m}"
  let roots := names.map String.toName
  let full ← closure env roots
  let root ← closure env [`GaussFourth.section33]
  for n in [`GaussFourth.section32, `GaussFourth.section32_half, `GaussFourth.crt_product,
      `ZMod.quadGaussSum_mul_coprime, `ZMod.quadGaussSum_one_of_odd_eq_I_pow,
      `IsPrimitiveRoot.sum_pow_sq_eq_prod_odd, `GaussFourth.prime_twist] do
    unless root.contains n do
      throw <| IO.userError s!"Missing historical proof dependency {n}"
    let path ← proofPath env `GaussFourth.section33 n
    IO.println s!"historical-path\t{String.intercalate " → " (path.map toString)}"
  for n in full.toList do
    let m ← owner env n
    let some ci := env.find? n | throw <| IO.userError s!"Missing {n}"
    if ci matches .axiomInfo _ then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
    IO.println s!"decl\t{m}\t{n}"
