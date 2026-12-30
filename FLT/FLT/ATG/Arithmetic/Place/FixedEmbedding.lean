-- Adapted for lean-problems/FLT from FLTspeedrun proof-lines (Apache-2.0). See NOTICE.
module -- Revised for ShortFLT9, adapted from OpenAI.
public import FLT.ATG.Arithmetic.Place.Padic

/-!
Fixed embedding at a finite place, abbreviating `PPlace.embedding`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
scoped instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

namespace FinPlace
variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)
def embedding : K →+* PadicAlgCl v.resPrime.val := PPlace.embedding ⟨v, rfl⟩
@[simp] lemma norm_embedding (x : K) : ‖v.embedding x‖ = v.abv x :=
  PPlace.norm_embedding (p := v.resPrime.val) ⟨v, rfl⟩ x
end FinPlace
end OAI.NumberTheory.Transcendence.Arith
