-- Adapted for lean-problems/FLT from FLTspeedrun proof-lines (Apache-2.0). See NOTICE.
module -- Revised for ShortFLT9, adapted from OpenAI.
public import FLT.ATG.Spectral.Cone.Costs
namespace OAI.NumberTheory.Beal.Cone
/-- Laws of cone prices. -/
public theorem costs : Costs where
  ord_slide := Proof.slide_ord
end OAI.NumberTheory.Beal.Cone
