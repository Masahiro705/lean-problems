-- Adapted for lean-problems/FLT from FLTspeedrun proof-lines (Apache-2.0). See NOTICE.
module -- Revised for ShortFLT9, adapted from OpenAI.
public import FLT.ATG.Spectral.Bose
public import FLT.ATG.Spectral.Gauss.Mirror

public noncomputable section
namespace OAI.NumberTheory.Beal
open Cone Gauss
/-- Law class: Bose universality. -/
class UnivBose : Prop where
  μ_eq {K A : Type} [Field K] [NumberField K] [Field A] [CharZero A] [IsAlgClosed A]
      {i : K →+* A} {S : Gauss.System i} (hv : S.Valid)
      {v v' t t'} (ht : 0 < t) (ht' : 0 < t') (s : S.Ω v t) (s' : S.Ω v' t')
      {p p'} (L : LocalModel S.B p) (L' : LocalModel S.B p')
      (h : L.toPriceAt = S.lab s) (h' : L'.toPriceAt = S.lab s') :
    L.μ = L'.μ
end OAI.NumberTheory.Beal
