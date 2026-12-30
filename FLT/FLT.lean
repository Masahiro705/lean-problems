-- Adapted for lean-problems/FLT from FLTspeedrun proof-lines (Apache-2.0). See NOTICE.
module
public import FLT.Obstruction
public import FLT.Reduction

/-! Fermat's Last Theorem via arithmetic tensor geometry. -/

open OAI.NumberTheory.Beal

/-- Fermat's Last Theorem for all natural exponents greater than two. -/
public theorem fermatLastTheorem : FermatLastTheorem :=
  flt_of_noCrossing noCrossing
