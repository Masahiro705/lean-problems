module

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
  have tail :
      (fun k => cofactorTerm (canonicalExtension J U) (k + J)) =
        fun k => cofactorWeight (J + 1 + k) * excess U J := by
    funext k
    rw [cofactorTerm, excess_canonicalExtension (by omega) (hU.1 J le_rfl)]
    rw [show k + J + 1 = J + 1 + k by omega]
  have htail : HasSum (fun k => cofactorTerm (canonicalExtension J U) (k + J))
      (excess U J / ((J : ℝ) + 1)) := by
    rw [tail]
    simpa only [Nat.cast_add, Nat.cast_one, one_div, div_eq_mul_inv, one_mul, mul_comm]
      using (hasSum_cofactorTail J).mul_right (excess U J)
  have head :
      (∑ k ∈ Finset.range J, cofactorTerm (canonicalExtension J U) k) =
        ∑ k ∈ Finset.range J, cofactorTerm U k := by
    apply Finset.sum_congr rfl
    intro k hk
    have h : k + 1 ≤ J := Finset.mem_range.mp hk
    rw [cofactorTerm, cofactorTerm, excess, excess, excessInt, excessInt,
      canonicalExtension_of_le h]
  have h := (hasSum_nat_add_iff (f := cofactorTerm (canonicalExtension J U)) J).mp htail
  rw [head, add_comm] at h
  exact h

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
