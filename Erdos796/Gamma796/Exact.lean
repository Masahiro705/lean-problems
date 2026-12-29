module

public import Gamma796.Rate

@[expose] public section

/-!
# Exact rational approximation by exhaustive finite optimization

The reference enumerator is intentionally simple. It gives a computable
specification for optimized solvers, without any effectiveness assumption
on the original real supremum.
-/

namespace Erdos796
namespace Enumeration

open FiniteCertificate

/-- The domain of each coordinate is already restricted to its own interval. -/
abbrev Code (J : ℕ) := (i : Fin (J+1)) → ↥((positiveIcc i.val).powerset)

def decode {J : ℕ} (c : Code J) (j : ℕ) : Finset ℕ :=
  if hj : j ≤ J then (c ⟨j, Nat.lt_succ_of_le hj⟩).val else ∅

def feasible (J : ℕ) : Finset (Code J) :=
  Finset.univ.filter fun c => Valid J (decode c)

theorem complete {J : ℕ} {U : ℕ → Finset ℕ} (hU : CompatiblePrefix J U) :
    ∃ c ∈ feasible J, prefixScore J (decode c) = prefixScore J U := by
  let c : Code J := fun i =>
    ⟨U i, Finset.mem_powerset.mpr (hU.1 i (Nat.le_of_lt_succ i.isLt))⟩
  have he : ∀ j ≤ J, decode c j = U j := by
    intro j hj
    simp [decode, c, hj]
  refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (valid_iff _ _).mpr ?_⟩, ?_⟩
  · constructor
    · intro j hj
      rw [he j hj]
      exact hU.1 j hj
    · intro i hi j hj
      rw [he i hi, he j hj]
      exact hU.2 i hi j hj
  · have hsum : (∑ k ∈ Finset.range J, cofactorTerm (decode c) k) =
        ∑ k ∈ Finset.range J, cofactorTerm U k := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      simp only [cofactorTerm, excess, excessInt, he (k+1) (Finset.mem_range.mp hk)]
    simp only [prefixScore, hsum, excess, excessInt, he _ le_rfl]

theorem feasible_nonempty (J : ℕ) : (feasible J).Nonempty := by
  obtain ⟨c,hc,_⟩ := complete (J := J) (compatible_compatiblePrefix primeFamily_compatible)
  exact ⟨c,hc⟩

def optimum (J : ℕ) : ℚ :=
  (feasible J).sup' (feasible_nonempty J) (fun c => score J (decode c))

theorem cast_optimum (J : ℕ) : (optimum J : ℝ) = finiteOptimum J := by
  apply le_antisymm
  · obtain ⟨c,hc,he⟩ := Finset.exists_mem_eq_sup' (feasible_nonempty J)
      (fun c => score J (decode c))
    rw [optimum, he, cast_score]
    exact prefixScore_le_finiteOptimum ((valid_iff _ _).mp (Finset.mem_filter.mp hc).2)
  · obtain ⟨U,hU,hu⟩ := finiteOptimum_attained J
    obtain ⟨c,hc,he⟩ := complete hU
    rw [← hu, ← he, ← cast_score, Rat.cast_le]
    exact Finset.le_sup' (fun d => score J (decode d)) hc

/-- A total function with a certified error for all positive precisions.
The cutoff is a worst-case guarantee, not a practical search size. -/
def approx (t : ℕ) : ℚ := optimum ((12*t)^6 + 1)

theorem approx_spec {t : ℕ} (ht : 0 < t) :
    0 < Gamma - (approx t : ℝ) ∧ Gamma - (approx t : ℝ) < 1 / (t : ℝ) := by
  rw [approx, cast_optimum]
  exact finiteOptimum_precision ht

end Enumeration
end Erdos796
