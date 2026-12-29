module

public import Erdos796.CanonicalScore
public import Erdos796.GammaFinite

@[expose] public section

/-! Exact finite certificates for the original variational constant. -/

namespace Erdos796

/-- Includes the full constant-excess tail, even for a negative last excess. -/
noncomputable def prefixScore (J : ℕ) (U : ℕ → Finset ℕ) : ℝ :=
  (∑ k ∈ Finset.range J, cofactorTerm U k) + excess U J / ((J : ℝ) + 1)

/-- The entire infinite value of a canonical extension is finite arithmetic. -/
theorem prefixScore_hasSum {J : ℕ} {U : ℕ → Finset ℕ} (hU : CompatiblePrefix J U) :
    HasSum (cofactorTerm (canonicalExtension J U)) (prefixScore J U) := by
  simpa only [prefixScore, prefixCofactorSum, Nat.cast_add, Nat.cast_one] using
    hasSum_cofactorTerm_canonicalExtension hU

theorem prefixScore_mem_gammaScores {J : ℕ} {U : ℕ → Finset ℕ}
    (hU : CompatiblePrefix J U) : prefixScore J U ∈ gammaScores :=
  ⟨_, compatible_canonicalExtension hU, (prefixScore_hasSum hU).summable,
    (prefixScore_hasSum hU).tsum_eq⟩

theorem prefixScore_le_Gamma {J : ℕ} {U : ℕ → Finset ℕ}
    (hU : CompatiblePrefix J U) : prefixScore J U ≤ Gamma :=
  le_csSup gammaScores_bddAbove (prefixScore_mem_gammaScores hU)

namespace FiniteCertificate

/-- No bound on products needs to be supplied. The support is computed. -/
def Valid (J : ℕ) (U : ℕ → Finset ℕ) : Prop :=
  (∀ j : Fin (J+1), U j ⊆ positiveIcc j) ∧
  ∀ i j : Fin (J+1), Certificate.PairCompatible (U i) (U j)

instance (J : ℕ) (U : ℕ → Finset ℕ) : Decidable (Valid J U) := by
  unfold Valid
  infer_instance

theorem valid_iff (J : ℕ) (U : ℕ → Finset ℕ) : Valid J U ↔ CompatiblePrefix J U := by
  constructor
  · intro h
    refine ⟨fun j hj => h.1 ⟨j, Nat.lt_succ_of_le hj⟩, ?_⟩
    intro i hi j hj
    exact (Certificate.pairCompatible_iff_all_products _ _).mp
      (h.2 ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩)
  · intro h
    refine ⟨fun j => h.1 j (Nat.le_of_lt_succ j.isLt), ?_⟩
    intro i j
    exact (Certificate.pairCompatible_iff_all_products _ _).mpr
      (h.2 i (Nat.le_of_lt_succ i.isLt) j (Nat.le_of_lt_succ j.isLt))

/-- Computable rational score. Index zero has no head term. -/
def score (J : ℕ) (U : ℕ → Finset ℕ) : ℚ :=
  (∑ k ∈ Finset.range J, Certificate.cofactorWeight (k+1) * (excessInt U (k+1) : ℚ)) +
    (excessInt U J : ℚ) / ((J : ℚ) + 1)

theorem cast_score (J : ℕ) (U : ℕ → Finset ℕ) :
    (score J U : ℝ) = prefixScore J U := by
  simp [score, prefixScore, cofactorTerm, cofactorWeight_eq_ratCast, excess]

/-- Complete decision procedure for a finite witness, including its claimed score. -/
def verify (J : ℕ) (U : ℕ → Finset ℕ) (q : ℚ) : Bool :=
  decide (Valid J U ∧ score J U = q)

theorem verify_iff (J : ℕ) (U : ℕ → Finset ℕ) (q : ℚ) :
    verify J U q = true ↔ CompatiblePrefix J U ∧ score J U = q := by
  simp only [verify, decide_eq_true_eq, valid_iff]

theorem sound {J : ℕ} {U : ℕ → Finset ℕ} {q : ℚ}
    (h : verify J U q = true) : (q : ℝ) ≤ Gamma := by
  obtain ⟨hU, rfl⟩ := (verify_iff J U q).mp h
  rw [cast_score]
  exact prefixScore_le_Gamma hU

end FiniteCertificate
end Erdos796
