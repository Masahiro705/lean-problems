import Lean

/-!
Audit the *built* modules, independently of the source scanner and the
exporter. Run with `lake env lean --run DependencyAudit.lean TriangleData roots.txt`.
The first pass traverses the named theorems. The second pass also starts from
all remaining declarations owned by this package, including private helpers,
regardless of their namespace. Output is a TSV graph on stdout, diagnostics on
stderr. No cached axiom summaries are used.
-/

open Lean

namespace Audit

/-- The plane angle definitions and elementary properties suffice. Reject
the entire remainder of Euclidean geometry, including Triangle, Congruence,
Angle.Sphere and both RightAngle modules, even if no theorem calls them.
The polar-coordinate cosine laws live *outside* Geometry. -/
def forbiddenModule (m : Name) : Bool :=
  ((`Mathlib.Geometry.Euclidean).isPrefixOf m &&
    ![`Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic,
      `Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine].contains m) ||
  [`Mathlib.Analysis.SpecialFunctions.Complex.Arg,
   `Mathlib.Analysis.SpecialFunctions.Complex.CircleMap,
   `Mathlib.Analysis.SpecialFunctions.Integrals.PosLog].any (·.isPrefixOf m)

/-- A second test on names, independent of the modules above. Check aliases,
vector and point forms, circumradius versions, and polar-coordinate variants
even if they were re-exported elsewhere. -/
def laws : List Name := [
  `EuclideanGeometry.law_cos, `EuclideanGeometry.law_sin,
  `EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle,
  `EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist,
  `EuclideanGeometry.sin_angle_div_dist_eq_sin_angle_div_dist,
  `EuclideanGeometry.dist_eq_dist_mul_sin_angle_div_sin_angle,
  `InnerProductGeometry.norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle,
  `InnerProductGeometry.sin_angle_mul_norm_eq_sin_angle_mul_norm,
  `InnerProductGeometry.sin_angle_div_norm_eq_sin_angle_div_norm,
  `InnerProductGeometry.angle_add_angle_sub_add_angle_sub_eq_pi,
  `EuclideanGeometry.angle_add_angle_add_angle_eq_pi,
  `EuclideanGeometry.Sphere.dist_div_sin_oangle_div_two_eq_radius,
  `EuclideanGeometry.Sphere.dist_div_sin_oangle_eq_two_mul_radius,
  `Affine.Triangle.dist_div_sin_angle_div_two_eq_circumradius,
  `Affine.Triangle.dist_div_sin_angle_eq_two_mul_circumradius,
  `Affine.Triangle.dist_div_sin_oangle_div_two_eq_circumradius,
  `Affine.Triangle.dist_div_sin_oangle_eq_two_mul_circumradius,
  `Complex.norm_sub_sq_eq_norm_sq_add_norm_sq_sub,
  `Complex.norm_sub_sq_eq_norm_sub_norm_sq_add,
  `norm_circleMap_sub_circleMap_sq]

/-- These helpers live in modules containing definitions we need. Reject all
reachable uses, even through other theorems. -/
def forbiddenDependency (n : Name) : Bool :=
  [`InnerProductGeometry.sin_angle_add, `InnerProductGeometry.sin_angle,
   `InnerProductGeometry.sin_angle_mul_norm_mul_norm,
   `norm_sub_sq, `norm_sub_sq_real, `norm_add_sq, `norm_add_sq_real,
   `norm_sub_mul_self, `norm_sub_mul_self_real, `norm_add_mul_self, `norm_add_mul_self_real,
   `Complex.normSq_sub,
   `norm_add_eq_sqrt_iff_real_inner_eq_zero, `norm_sub_eq_sqrt_iff_real_inner_eq_zero,
   `sorryAx, `Lean.trustCompiler, `Lean.ofReduceBool, `Lean.ofReduceNat].contains n ||
  match n with
  | .str _ s => s.startsWith "norm_add_sq_eq_norm_sq_add_norm_sq" ||
      s.startsWith "norm_sub_sq_eq_norm_sq_add_norm_sq" ||
      s.startsWith "dist_sq_eq_dist_sq_add_dist_sq" ||
      s.startsWith "dist_div_sin_angle" || s.startsWith "dist_div_sin_oangle" ||
      s.startsWith "sin_angle_mul_dist_eq" || s.startsWith "sin_angle_div_dist_eq" ||
      s.startsWith "sin_angle_mul_norm_eq" || s.startsWith "sin_angle_div_norm_eq" ||
      s == "law_cos" || s == "law_sin"
  | _ => false

def owner (env : Environment) (n : Name) : IO Name := do
  let some i := env.getModuleIdxFor? n | throw <| IO.userError s!"No origin for {n}"
  return env.header.moduleNames[i.toNat]!

/-- The kernel dependencies that are not explicit in a type or body.
A recursor rule can mention constants not occurring in the recursor type. -/
def structural (c : ConstantInfo) : List Name :=
  match c with
  | .inductInfo i => i.all ++ i.ctors
  | .ctorInfo i => [i.induct]
  | .recInfo i => i.rules.foldl (fun ns r => r.ctor :: r.rhs.getUsedConstants.toList ++ ns) i.all
  | _ => []

structure Report where
  seen : NameSet := {}
  axioms : NameSet := {}
  edges : Nat := 0

def walk (env : Environment) (start : List Name) (initial : Report) : IO Report := do
  let mut todo := start.map (fun n => (n, ([] : List Name)))
  let mut seen := initial.seen
  let mut axs := initial.axioms
  let mut edges := initial.edges
  while !todo.isEmpty do
    let (n, path) := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.checked.get.find? n | throw <| IO.userError s!"Missing body for {n}"
    let m ← owner env n
    IO.println s!"decl\t{m}\t{n}"
    let route := n :: path
    -- The only allowable Euclidean-geometry constants are the two angle
    -- definitions. In particular no angle theorem is used, even privately.
    if (`Mathlib.Geometry.Euclidean).isPrefixOf m &&
        ![`EuclideanGeometry.angle, `InnerProductGeometry.angle].contains n then
      throw <| IO.userError s!"Non-definitional geometry dependency in {m}: {route.reverse}"
    if forbiddenDependency n || forbiddenModule m then
      throw <| IO.userError s!"Forbidden dependency in {m}: {route.reverse}"
    if ci matches .axiomInfo _ then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}: {route.reverse}"
      axs := axs.insert n
      IO.println s!"axiom\t{n}"
    let body := (ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[]
    for (kind, ds) in [("type", ci.type.getUsedConstants), ("body", body),
                       ("structural", (structural ci).toArray)] do
      for dep in ds do
        if dep == n then continue
        -- The complex norm's triangle inequality uses the elementary
        -- coordinate addition identity. Reject every other use of it.
        if dep == `Complex.normSq_add && n != `Complex.norm_add_le' then
          throw <| IO.userError s!"Unexpected use of Complex.normSq_add: {route.reverse}"
        IO.println s!"edge\t{kind}\t{n}\t{dep}"
        edges := edges + 1
        unless seen.contains dep do todo := (dep, route) :: todo
  return ⟨seen, axs, edges⟩

def run (project : Name) (roots : List Name) : IO Unit := do
  if roots.isEmpty || roots.eraseDups.length != roots.length then
    throw <| IO.userError "Empty or duplicate root list"
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := project}] {} (level := .private) (leakEnv := true)
  unless env.header.moduleNames.size == env.header.moduleData.size do
    throw <| IO.userError "Incomplete module table"
  let mut localNames := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    IO.println s!"import\t{m}"
    if forbiddenModule m then throw <| IO.userError s!"Forbidden import: {m}"
    for imp in data.imports do
      IO.println s!"requires\t{m}\t{imp.module}"
    if project.isPrefixOf m then
      localNames := localNames ++ data.constNames
  for n in laws do
    if (env.checked.get.find? n).isSome then
      throw <| IO.userError s!"Forbidden declaration present: {n}"
  for n in roots do
    unless localNames.contains n && (env.checked.get.find? n matches some (.thmInfo _)) do
      throw <| IO.userError s!"Missing project theorem: {n}"
    IO.println s!"root\t{n}"
  let named ← walk env roots {}
  let full ← walk env localNames.toList named
  let result := s!"modules={env.header.moduleNames.size} roots={roots.length} " ++
    s!"namedClosure={named.seen.size} projectDeclarations={localNames.size} " ++
    s!"fullClosure={full.seen.size} edges={full.edges} axioms={full.axioms.toList} " ++
    s!"absentLawNames={laws.length} forbidden=0"
  IO.println s!"summary\t{result}"
  IO.eprintln result

end Audit

def main (args : List String) : IO Unit := do
  let [project, file] := args
    | throw <| IO.userError "Usage: DependencyAudit.lean MODULE ROOTS_FILE"
  let names := ((← IO.FS.readFile file).splitToList Char.isWhitespace).filter (!·.isEmpty)
  Audit.run project.toName (names.map String.toName)
