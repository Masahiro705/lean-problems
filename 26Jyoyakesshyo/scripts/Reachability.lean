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

def owner (env : Environment) (n : Name) : IO Name := do
  let some id := env.getModuleIdxFor? n
    | throw <| IO.userError s!"Unknown module for {n}"
  return env.header.moduleNames[id.toNat]!

/-- The project-only option is used for dependency controls only. Mathlib
is imported before the project and cannot refer back to its theorems. -/
def closure (env : Environment) (roots : List Name) (projectOnly := false) : IO NameSet := do
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    if projectOnly && !(`Jyoya).isPrefixOf (← owner env n) then continue
    let some info := env.find? n
      | throw <| IO.userError s!"Missing declaration {n}"
    seen := seen.insert n
    todo := related info ++ todo
  return seen

/-- Use Lean's source declaration index for names and the environment for
their kinds. Walk the sources so a file omitted from the umbrella import or
a stale index left behind by a rename cannot silently supply coverage. -/
def checkCoverage (env : Environment) (roots : List Name) : IO Unit := do
  let sources := (← System.FilePath.walkDir "Jyoya").push "Jyoya.lean"
  for source in sources do
    unless source.extension == some "lean" do continue
    let index := System.FilePath.mk ".lake/build/lib/lean" / source.withExtension "ilean"
    let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile index)
    let decls ← IO.ofExcept <| (json.getObjVal? "decls").bind Json.getObj?
    for (s, _) in decls.toList do
      let n := s.toName
      if isPrivateName n then continue
      let some ci := env.find? n | throw <| IO.userError s!"Missing declaration {n} from {source}"
      if ci matches .thmInfo _ then
        unless roots.contains n do throw <| IO.userError s!"Missing audit root {n} from {source}"

def controls (env : Environment) : IO Unit := do
  let originals := [`Jyoya.Problem1.solution, `Jyoya.Problem2.solution, `Jyoya.Problem3.solution,
    `Jyoya.Problem4.solution, `Jyoya.Problem5.solution, `Jyoya.Problem6.solution]
  let forbidden := originals ++ [`Jyoya.Problem3.coordinate_solution, `Jyoya.Problem3.Audit.conclusion,
    `Jyoya.Problem3.Audit.all_drawings, `Jyoya.Problem3.full, `Jyoya.Problem3.Audit.full]
  for n in [`Jyoya.Problem1.divisor_iff, `Jyoya.Problem2.Audit.attainable_eq,
      `Jyoya.Problem3.Audit.normalize, `Jyoya.Problem3.Audit.construction,
      `Jyoya.Problem3.Audit.drawing_unique, `Jyoya.Problem3.Audit.no_segment_intersection,
      `Jyoya.Problem4.equation_iff, `Jyoya.Problem5.denominator_ne_zero, `Jyoya.Problem5.quotient_iff,
      `Jyoya.Audit6.statement_iff, `Jyoya.Audit6.lists_iff, `Jyoya.Audit6.roots_exist] do
    let d ← closure env [n] true
    unless d.contains n do throw <| IO.userError s!"Missing project declaration {n}"
    for f in forbidden do
      if d.contains f then throw <| IO.userError s!"Unexpected dependency from {n} to {f}"
    IO.println s!"independent\t{n}"
  let checks := [`Jyoya.Problem1.solution_integer, `Jyoya.Problem2.Audit.minimum_int,
    `Jyoya.Problem3.full, `Jyoya.Problem4.unique_solution, `Jyoya.Problem5.solution_integer,
    `Jyoya.Audit6.audit]
  for n in checks, f in originals do
    let d ← closure env [n] true
    unless d.contains f do throw <| IO.userError s!"Expected dependency from {n} to {f}"
    IO.println s!"uses\t{n}\t{f}"
  for n in [`Jyoya.Problem3.full, `Jyoya.Problem3.Audit.full] do
    let d ← closure env [n] true
    for f in [`Jyoya.Problem3.Audit.drawing_unique, `Jyoya.Problem3.Audit.all_drawings,
        `Jyoya.Problem3.coordinate_construction, `Jyoya.Problem3.coordinate_extension,
        `Jyoya.Problem3.Audit.conclusion, `Jyoya.Problem3.coordinate_solution] do
      unless d.contains f do throw <| IO.userError s!"Expected dependency from {n} to {f}"
      IO.println s!"uses\t{n}\t{f}"
  unless (← closure env [`Jyoya.Problem3.Audit.full] true).contains `Jyoya.Problem3.full do
    throw <| IO.userError "The compatibility wrapper must use Jyoya.Problem3.full"

def main (names : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Jyoya}] {} (level := .private) (leakEnv := true)
  let roots := names.map String.toName
  unless roots.take 6 == [`Jyoya.Problem1.solution, `Jyoya.Problem2.solution, `Jyoya.Problem3.full,
      `Jyoya.Problem4.solution, `Jyoya.Problem5.solution, `Jyoya.Problem6.solution] do
    throw <| IO.userError "The six final theorems must be the first audit roots"
  unless roots.Nodup do throw <| IO.userError "Duplicate audit roots"
  for root in roots do
    let some (.thmInfo _) := env.find? root | throw <| IO.userError s!"Not a theorem: {root}"
    let mod ← owner env root
    unless (`Jyoya).isPrefixOf mod do
      throw <| IO.userError s!"Unexpected source module for {root}"
    IO.println s!"root\t{mod}\t{root}"
  checkCoverage env roots
  controls env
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
