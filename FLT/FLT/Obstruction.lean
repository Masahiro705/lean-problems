-- Adapted for lean-problems/FLT from FLTspeedrun proof-lines (Apache-2.0). See NOTICE.
module
public import FLT.ATG.Diagonal.DiskPanel
public import FLT.ATG.Diagonal.DiskRouting
public import FLT.ATG.Diagonal.GrammarStep
public import FLT.ATG.Diagonal.HostSimulate
public import FLT.ATG.Diagonal.PatchFinish
public import FLT.ATG.Diagonal.PhaseA
public import FLT.ATG.Diagonal.PhaseBOutput
public import FLT.ATG.Diagonal.SeparatorMeso
namespace OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
public theorem noCrossing : NoCrossing := by
  have panels := @HasPanelCert.assemblyStep HasNames.assemblyStep
  have compression := @PatchImpliesCompression.assemblyStep panels
    HasOpenLift.assemblyStep SparseGenus.assemblyStep HasSeparator.assemblyStep
  have meso := HasMeso.assemblyStep
  have phaseA := @CompressionImpliesPhaseA.assemblyStep SparseGenus.assemblyStep meso
  exact NoCrossing.assemblyStep Host.assemblyStep CrossingImpliesPatch.assemblyStep
    compression phaseA Recut.assemblyStep
end OAI.NumberTheory.Beal
