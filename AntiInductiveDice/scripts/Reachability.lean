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
      if (`AntiInductiveDice).isPrefixOf (← owner env child) then
        todo := (child :: path) :: todo
  throw <| IO.userError s!"Missing body-only route {start} to {goal}"

def main (names : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `AntiInductiveDice}] {} (level := .private) (leakEnv := true)
  for m in env.header.moduleNames do
    IO.println s!"import\t{m}"
  let roots := names.map String.toName
  let full ← closure env roots
  for (start, goal) in [
      (`AntiInductiveDice.win_gap_remainder, `AntiInductiveDice.Edge.uniform_taylor),
      (`AntiInductiveDice.win_gap_remainder, `AntiInductiveDice.Edge.char_expansion),
      (`AntiInductiveDice.win_gap_remainder, `AntiInductiveDice.Edge.Expansion.log),
      (`AntiInductiveDice.win_gap_remainder, `AntiInductiveDice.dice_moment),
      (`AntiInductiveDice.win_gap_remainder, `AntiInductiveDice.H_integral),
      (`AntiInductiveDice.win_gap_second_limit, `AntiInductiveDice.Edge.profile_integral),
      (`AntiInductiveDice.Edge.Lattice.two_terms, `AntiInductiveDice.Edge.uniform_taylor),
      (`AntiInductiveDice.Edge.Lattice.two_terms, `AntiInductiveDice.Edge.inversion),
      (`AntiInductiveDice.Edge.Lattice.two_terms, `AntiInductiveDice.Edge.maximal_strict),
      (`AntiInductiveDice.Edge.Lattice.two_terms, `AntiInductiveDice.Edge.units_gap),
      (`AntiInductiveDice.Edge.Lattice.second, `AntiInductiveDice.Edge.fourier_asymptotics),
      (`AntiInductiveDice.Edge.Lattice.leading, `AntiInductiveDice.Edge.third_order),
      (`AntiInductiveDice.Edge.Lattice.convergence, `AntiInductiveDice.Edge.saw_criterion),
      (`AntiInductiveDice.Edge.inversion, `AntiInductiveDice.shifted_integral),
      (`AntiInductiveDice.Edge.inversion, `AntiInductiveDice.shifted_identity),
      (`AntiInductiveDice.Edge.inversion, `AntiInductiveDice.Edge.sum_char),
      (`AntiInductiveDice.Edge.uniform_taylor, `AntiInductiveDice.Edge.Jet.exp),
      (`AntiInductiveDice.Edge.uniform_taylor, `AntiInductiveDice.Edge.weight_jet),
      (`AntiInductiveDice.win_gap_limit, `AntiInductiveDice.H_integral),
      (`AntiInductiveDice.win_gap_limit, `AntiInductiveDice.difference_eq_wins),
      (`AntiInductiveDice.win_gap_limit, `AntiInductiveDice.im_pow_lower),
      (`AntiInductiveDice.win_gap_limit, `AntiInductiveDice.far_bounds),
      (`AntiInductiveDice.win_gap_limit, `AntiInductiveDice.gauss2),
      (`AntiInductiveDice.dice_correction_integral, `AntiInductiveDice.correction_integral),
      (`AntiInductiveDice.shifted_integral, `AntiInductiveDice.kernel_integral),
      (`AntiInductiveDice.only_four, `AntiInductiveDice.large),
      (`AntiInductiveDice.only_four, `AntiInductiveDice.small),
      (`AntiInductiveDice.large, `AntiInductiveDice.H_integral),
      (`AntiInductiveDice.large, `AntiInductiveDice.local_H),
      (`AntiInductiveDice.large, `AntiInductiveDice.N_far),
      (`AntiInductiveDice.small, `AntiInductiveDice.row_succ),
      (`AntiInductiveDice.small, `AntiInductiveDice.mass_eq),
      (`AntiInductiveDice.only_four, `AntiInductiveDice.total_shift)] do
    let path ← proofPath env start goal
    IO.println s!"proof-path\t{String.intercalate " → " (path.map toString)}"
  for n in full.toList do
    let m ← owner env n
    let some ci := env.find? n | throw <| IO.userError s!"Missing {n}"
    if ci matches .axiomInfo _ then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
    IO.println s!"decl\t{m}\t{n}"
