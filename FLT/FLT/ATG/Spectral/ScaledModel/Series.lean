-- Adapted for lean-problems/FLT from FLTspeedrun proof-lines (Apache-2.0). See NOTICE.
module -- Revised for ShortFLT9, adapted from OpenAI.
public import FLT.ATG.Spectral.ScaledModel
public import FLT.ATG.Spectral.ProbeCalculus.ReadBridge

public noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel
variable {K : Type} [Field K] [NumberField K]
    {v : OAI.NumberTheory.Transcendence.Arith.FinPlace K} {κ : ℝ}

/-- Total series for the probe calculus in a zoom lab. -/
abbrev series (Z : ScaledModel v κ) : ProbeCalculus.Series Z.U :=
  ⟨fun j => (Z.lab j.1).toPriceAt.lab⟩
end OAI.NumberTheory.Beal.ScaledModel
