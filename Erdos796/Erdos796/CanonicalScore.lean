module

-- Extracted from Gajjala's ModelLimitFinite (see NOTICE).
public import Erdos796.CanonicalCompatibility

@[expose] public section

/-!
# The exact score of a canonical extension

The first `J` terms are unchanged. After that, the excess stays constant,
so the telescoping weights give a tail of `excess U J / (J + 1)`. The
identity holds at cutoff zero and for negative excess as well.
-/

namespace Erdos796

/-- The weighted excess of the first `J` positive fibres.  The summation
index `k = 0, ..., J-1` corresponds to the cofactor index `j = k+1`. -/
noncomputable def prefixCofactorSum (J : ℕ) (U : ℕ → Finset ℕ) : ℝ :=
  ∑ k ∈ Finset.range J, cofactorTerm U k

/-- Before the cutoff, canonical extension leaves every cofactor-series term
unchanged. -/
theorem cofactorTerm_canonicalExtension_of_lt
    {J k : ℕ} {U : ℕ → Finset ℕ} (hk : k < J) :
    cofactorTerm (canonicalExtension J U) k = cofactorTerm U k := by
  simp only [cofactorTerm, excess, excessInt, canonicalExtension_of_le (show k + 1 ≤ J from hk)]

theorem prefixCofactorSum_canonicalExtension
    (J : ℕ) (U : ℕ → Finset ℕ) :
    prefixCofactorSum J (canonicalExtension J U) = prefixCofactorSum J U := by
  rw [prefixCofactorSum, prefixCofactorSum]
  apply Finset.sum_congr rfl
  intro k hk
  exact cofactorTerm_canonicalExtension_of_lt (Finset.mem_range.mp hk)

/-- Every term after the cutoff is the cutoff excess times the corresponding
cofactor weight. -/
theorem cofactorTerm_canonicalExtension_tail
    {J : ℕ} {U : ℕ → Finset ℕ} (hU : CompatiblePrefix J U)
    (k : ℕ) :
    cofactorTerm (canonicalExtension J U) (k + J) =
      excess U J * cofactorWeight (J + 1 + k) := by
  rw [cofactorTerm, excess_canonicalExtension (by omega) (hU.1 J le_rfl),
    show k + J + 1 = J + 1 + k by omega, mul_comm]

/-- The canonical tail has the exact value `e_J/(J+1)`. -/
theorem hasSum_cofactorTerm_canonicalExtension_tail
    {J : ℕ} {U : ℕ → Finset ℕ} (hU : CompatiblePrefix J U) :
    HasSum (fun k : ℕ => cofactorTerm (canonicalExtension J U) (k + J))
      (excess U J / (J + 1 : ℕ)) := by
  simpa only [cofactorTerm_canonicalExtension_tail hU, mul_one_div] using
    (hasSum_cofactorTail J).mul_left (excess U J)

/-- Exact evaluation of the complete canonical-extension series. -/
theorem hasSum_cofactorTerm_canonicalExtension
    {J : ℕ} {U : ℕ → Finset ℕ} (hU : CompatiblePrefix J U) :
    HasSum (cofactorTerm (canonicalExtension J U))
      (prefixCofactorSum J U + excess U J / (J + 1 : ℕ)) := by
  rw [← prefixCofactorSum_canonicalExtension J U, add_comm]
  exact (hasSum_nat_add_iff (f := cofactorTerm (canonicalExtension J U)) J).mp
    (hasSum_cofactorTerm_canonicalExtension_tail hU)

theorem canonicalExtension_hasCofactorValue
    {J : ℕ} {U : ℕ → Finset ℕ} (hU : CompatiblePrefix J U) :
    HasCofactorValue (canonicalExtension J U) :=
  (hasSum_cofactorTerm_canonicalExtension hU).summable

/-- The canonical extension is exactly its weighted prefix plus the
telescoping cutoff tail. -/
theorem cofactorValue_canonicalExtension_eq
    {J : ℕ} {U : ℕ → Finset ℕ} (hU : CompatiblePrefix J U) :
    cofactorValue (canonicalExtension J U) =
      prefixCofactorSum J U + excess U J / (J + 1 : ℕ) :=
  (hasSum_cofactorTerm_canonicalExtension hU).tsum_eq

end Erdos796
