-- Adapted for lean-problems/FLT from FLTspeedrun proof-lines (Apache-2.0). See NOTICE.
module -- Revised for ShortFLT9, adapted from OpenAI.
public import FLT.ATG.Price.Arch
import FLT.ATG.Price.Descent
public import FLT.ATG.Diagonal.PatchCrossing
import FLT.ATG.Price.HeightProfile
import FLT.ATG.Price.TensorPrice.Square
import FLT.ATG.Price.Cube.Amplification
import FLT.ATG.Price.Envelope.Close


namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor.Diagonal Schanuel
/-- Arithmetic price comparison (`r:input`, finite form).
Build **one** price on the algebraic closure (even, any given
algebraic extension) of ℚ, providing the product formula estimate for
all number fields in it and all nonzero placed integral tensors. -/
public theorem ColdPrice.exists_pf (hc : NoCrossing) (A : Type)
    [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] : ∃ H : ColdPrice A, H.ProductFormula :=
  (Envelope.localProductFormula_of_height (Price.Height.exists_of_heightObstruction
    (TensorHeight.HeightObstruction.of_estimates
      (Cube.of_estimates fun K _ _ => @TensorPrice.plane hc K _ _)))).global
end OAI.NumberTheory.ExtendedRiemannHypothesis
