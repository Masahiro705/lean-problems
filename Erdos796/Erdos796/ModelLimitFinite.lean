module

-- Ported from Gajjala (see NOTICE). Shared prefix evaluation lives in CanonicalScore.
public import Erdos796.CanonicalScore
public import Erdos796.GammaFinite
public import Erdos796.BucketCompression
public import Erdos796.Model

@[expose] public section

/-!
# The finite core of the cofactor-model limit

The canonical score gives the uniform prefix inequality used in the upper
bound and an exact error formula for truncating any summable compatible family.
-/

namespace Erdos796

open Filter Topology
open scoped BigOperators

/-- Every compatible summable cofactor value is bounded by the variational
supremum `Gamma`. -/
theorem cofactorValue_le_Gamma {U : ℕ → Finset ℕ}
    (hU : Compatible U) (hValue : HasCofactorValue U) :
    cofactorValue U ≤ Gamma := by
  rw [Gamma_eq_sSup_gammaScores]
  exact le_csSup gammaScores_bddAbove ⟨U, hU, hValue, rfl⟩

/-- The elementary lower bound `e_J ≥ -1-π(J)`, coming only from the
nonnegativity of the fibre cardinality. -/
theorem neg_one_add_primeCounting_le_excess (U : ℕ → Finset ℕ) (J : ℕ) :
    -((1 : ℝ) + Nat.primeCounting J) ≤ excess U J := by
  have hcard : 0 ≤ ((U J).card : ℝ) := by positivity
  have hreal :
      -((1 : ℝ) + Nat.primeCounting J) ≤
        ((U J).card : ℝ) - 1 - Nat.primeCounting J := by
    linarith
  simpa [excess, excessInt, Int.cast_sub, Int.cast_natCast] using hreal

/-- Exact finite-prefix inequality from the model-limit proof:

`sum_{j≤J} w_j e_j ≤ Gamma + (1+π(J))/(J+1)`.
-/
theorem prefixCofactorSum_le_Gamma_add_primeError
    {J : ℕ} {U : ℕ → Finset ℕ} (hU : CompatiblePrefix J U) :
    prefixCofactorSum J U ≤
      Gamma + ((1 : ℝ) + Nat.primeCounting J) / (J + 1 : ℕ) := by
  have hcompat : Compatible (canonicalExtension J U) :=
    compatible_canonicalExtension hU
  have hvalue : HasCofactorValue (canonicalExtension J U) :=
    canonicalExtension_hasCofactorValue hU
  have hGamma := cofactorValue_le_Gamma hcompat hvalue
  rw [cofactorValue_canonicalExtension_eq hU] at hGamma
  have hden : (0 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by positivity
  have htailLower :
      -(((1 : ℝ) + Nat.primeCounting J) / (J + 1 : ℕ)) ≤
        excess U J / (J + 1 : ℕ) := by
    have h := div_le_div_of_nonneg_right
      (neg_one_add_primeCounting_le_excess U J) hden
    simpa only [neg_div] using h
  linarith

/-! ## Exact comparison with an original finite-valued family -/

/-- A summable cofactor series splits exactly into its first `J` terms and
the translated infinite tail. -/
theorem cofactorValue_eq_tail_add_prefix
    {U : ℕ → Finset ℕ} (hValue : HasCofactorValue U) (J : ℕ) :
    cofactorValue U =
      (∑' k : ℕ, cofactorTerm U (k + J)) + prefixCofactorSum J U := by
  have htail : Summable (fun k : ℕ => cofactorTerm U (k + J)) :=
    (summable_nat_add_iff J).mpr hValue
  have hfull :=
    (hasSum_nat_add_iff (f := cofactorTerm U) J).mp htail.hasSum
  simpa [cofactorValue, prefixCofactorSum] using hfull.tsum_eq

/-- Exact truncation error: replacing the tail of a finite-valued compatible
family by its canonical prime tail changes the value by the new exact tail
`e_J/(J+1)` minus the old translated tail. -/
theorem cofactorValue_canonicalExtension_sub_eq
    {U : ℕ → Finset ℕ} (hU : Compatible U)
    (hValue : HasCofactorValue U) (J : ℕ) :
    cofactorValue (canonicalExtension J U) - cofactorValue U =
      excess U J / (J + 1 : ℕ) -
        ∑' k : ℕ, cofactorTerm U (k + J) := by
  have hPrefix : CompatiblePrefix J U := compatible_compatiblePrefix hU
  rw [cofactorValue_canonicalExtension_eq hPrefix,
    cofactorValue_eq_tail_add_prefix hValue J]
  ring

/-- Quantitative approximation inequality with no analytic assumptions. -/
theorem abs_cofactorValue_canonicalExtension_sub_le
    {U : ℕ → Finset ℕ} (hU : Compatible U)
    (hValue : HasCofactorValue U) (J : ℕ) :
    |cofactorValue (canonicalExtension J U) - cofactorValue U| ≤
      |excess U J / (J + 1 : ℕ)| +
        |∑' k : ℕ, cofactorTerm U (k + J)| := by
  rw [cofactorValue_canonicalExtension_sub_eq hU hValue J]
  exact abs_sub _ _

/-- Hence any cutoff at which both the original tail and the exact canonical
tail are small gives a correspondingly accurate canonical approximation. -/
theorem abs_cofactorValue_canonicalExtension_sub_lt_two_mul
    {U : ℕ → Finset ℕ} (hU : Compatible U)
    (hValue : HasCofactorValue U) {J : ℕ} {eps : ℝ}
    (hCanonical : |excess U J / (J + 1 : ℕ)| < eps)
    (hOriginal : |∑' k : ℕ, cofactorTerm U (k + J)| < eps) :
    |cofactorValue (canonicalExtension J U) - cofactorValue U| < 2 * eps := by
  calc
    |cofactorValue (canonicalExtension J U) - cofactorValue U| ≤
        |excess U J / (J + 1 : ℕ)| +
          |∑' k : ℕ, cofactorTerm U (k + J)| :=
      abs_cofactorValue_canonicalExtension_sub_le hU hValue J
    _ < eps + eps := add_lt_add hCanonical hOriginal
    _ = 2 * eps := by ring

/-- The old translated tail itself tends to zero for every summable cofactor
series.  Controlling the separate exact canonical correction is the only
remaining input needed for convergence of the canonical truncations. -/
theorem tendsto_cofactorTail_zero (U : ℕ → Finset ℕ)
    (_hValue : HasCofactorValue U) :
    Tendsto (fun J : ℕ => ∑' k : ℕ, cofactorTerm U (k + J))
      atTop (nhds 0) :=
  tendsto_sum_nat_add (cofactorTerm U)

end Erdos796
