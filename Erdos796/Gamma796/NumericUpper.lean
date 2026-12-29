module

public import Gamma796.Upper

@[expose] public section

/-!
# Finite factor covers for an explicit upper bound

The j-th fibre sits in a multiplicative grid L × R. Picking one
factorization of each element makes a C₄-free graph. We may reuse a grid
at all smaller j by discarding the right factors above j.
-/

namespace Erdos796
namespace UpperCertificate

open GammaBound

/-- A rectangular multiplicative cover of an arbitrary Sidon fibre. -/
theorem card_le_of_grid {A L R : Finset ℕ}
    (hA : ∀ m, productRepCount A A m ≤ 2)
    (h : ∀ a ∈ A, ∃ e ∈ L ×ˢ R, edgeProduct e = a) :
    A.card ≤ R.card + L.card.choose 2 := by
  classical
  have h' : ∀ a, ∃ e, a ∈ A → e ∈ L ×ˢ R ∧ edgeProduct e = a := by
    intro a
    by_cases ha : a ∈ A
    · obtain ⟨e, he, heq⟩ := h a ha
      exact ⟨e, fun _ => ⟨he, heq⟩⟩
    · exact ⟨(0, 0), fun ha' => (ha ha').elim⟩
  choose f hf using h'
  have hprod : ∀ a ∈ A, edgeProduct (f a) = a := fun a ha => (hf a ha).2
  have hsub : A.image f ⊆ L ×ˢ R := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    exact (hf a ha).1
  have hmem : ∀ e ∈ A.image f, edgeProduct e ∈ A := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    rwa [hprod a ha]
  have hfree := c4Free_of_factor_edges hmem
    (SidonCardBound.edgeProduct_injective_on_image hprod) hA
  have hcount := edgeCount_le_card_add_choose hfree L R
  rw [edgeCount_eq_card_of_subset_product hsub] at hcount
  have hinj : Set.InjOn f ↑A := by
    intro a ha b hb hab
    exact (hprod a ha).symm.trans ((congrArg edgeProduct hab).trans (hprod b hb))
  rwa [Finset.card_image_of_injOn hinj] at hcount

/-- Right factors encoded by a bit set. A witness for a is a left
divisor in [1,D] with the quotient bit set. -/
def Covers (N D bits : ℕ) : Prop :=
  ∀ k : Fin N, ∃ d : Fin D, d.val + 1 ∣ k.val + 1 ∧
    bits.testBit ((k.val + 1) / (d.val + 1)) = true

instance (N D bits : ℕ) : Decidable (Covers N D bits) := by
  unfold Covers
  infer_instance

def gridBound (D bits j : ℕ) : ℕ :=
  Nat.count (fun r => bits.testBit r = true) (j + 1) + D.choose 2

theorem card_le_gridBound {N D bits j : ℕ} {A : Finset ℕ}
    (hc : Covers N D bits) (hj : j ≤ N) (hsub : A ⊆ positiveIcc j)
    (hA : ∀ m, productRepCount A A m ≤ 2) :
    A.card ≤ gridBound D bits j := by
  let R := (Finset.range (j + 1)).filter (fun r => bits.testBit r = true)
  have h : ∀ a ∈ A, ∃ e ∈ positiveIcc D ×ˢ R, edgeProduct e = a := by
    rintro (_|k) ha
    · have := (mem_positiveIcc.mp (hsub ha)).1
      omega
    have hk := (mem_positiveIcc.mp (hsub ha)).2
    obtain ⟨d, hd, hbit⟩ := hc ⟨k, by omega⟩
    refine ⟨(d.val + 1, (k + 1) / (d.val + 1)), Finset.mem_product.mpr ⟨?_, ?_⟩,
      Nat.mul_div_cancel' hd⟩
    · exact mem_positiveIcc.mpr ⟨by omega, d.isLt⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hbit⟩
      exact Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans hk)
  have hb := card_le_of_grid hA h
  rw [gridBound, Nat.count_eq_card_filter_range]
  simpa only [positiveIcc, Nat.card_Icc, Nat.add_sub_cancel] using hb

/-- Construct each bit set in increasing order, inserting j exactly
when the earlier right factors do not cover j. Only coverage matters. -/
def bits₂ : ℕ := 0x1babbbabababbbaba
def bits₄ : ℕ := 0x1a9e3af28e28a2be2

theorem covers₂ : Covers 64 2 bits₂ := by decide +kernel
theorem covers₄ : Covers 64 4 bits₄ := by decide +kernel

def cap (j : ℕ) : ℕ :=
  min j (min (gridBound 2 bits₂ j) (gridBound 4 bits₄ j))

theorem card_le_cap {U : ℕ → Finset ℕ} (hU : CompatiblePrefix 64 U)
    {j : ℕ} (hj : j ≤ 64) : (U j).card ≤ cap j := by
  have hsub := hU.1 j hj
  have hrep := hU.2 j hj j hj
  have hcard : (U j).card ≤ j := by
    simpa [positiveIcc] using Finset.card_le_card hsub
  exact le_min hcard (le_min (card_le_gridBound covers₂ hj hsub hrep)
    (card_le_gridBound covers₄ hj hsub hrep))

def upperTerm (k : ℕ) : ℚ :=
  Certificate.cofactorWeight (k + 1) * ((cap (k + 1) : ℚ) - 1 - Nat.primeCounting (k + 1))

theorem cofactorTerm_le_upperTerm {U : ℕ → Finset ℕ} (hU : CompatiblePrefix 64 U)
    {k : ℕ} (hk : k < 64) : cofactorTerm U k ≤ (upperTerm k : ℝ) := by
  have hcard : ((U (k + 1)).card : ℝ) ≤ cap (k + 1) := by
    exact_mod_cast card_le_cap hU hk
  rw [cofactorTerm, upperTerm, Rat.cast_mul, ← cofactorWeight_eq_ratCast]
  apply mul_le_mul_of_nonneg_left _ (cofactorWeight_nonneg _)
  simp only [excess, excessInt, Int.cast_sub, Int.cast_one, Int.cast_natCast,
    Rat.cast_sub, Rat.cast_one, Rat.cast_natCast]
  linarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem upperTerm_sum : (∑ k ∈ Finset.range 64, upperTerm k) < (27 / 40 : ℚ) := by
  decide +kernel

end UpperCertificate

open UpperCertificate

theorem Gamma_lt_24_div_5 : Gamma < 24 / 5 := by
  have hbound : ∀ U : ℕ → Finset ℕ, CompatiblePrefix 64 U →
      (∑ k ∈ Finset.range 64, cofactorTerm U k) ≤
        ((∑ k ∈ Finset.range 64, upperTerm k : ℚ) : ℝ) := by
    intro U hU
    rw [Rat.cast_sum]
    exact Finset.sum_le_sum fun k hk => cofactorTerm_le_upperTerm hU (Finset.mem_range.mp hk)
  have h₁ := Gamma_le_prefix_bound_add_tail (by decide : 0 < 64) hbound
  have h₂ : ((∑ k ∈ Finset.range 64, upperTerm k : ℚ) : ℝ) < 27 / 40 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr upperTerm_sum
    push_cast at h ⊢
    exact h
  have h₃ : gammaTailBound 64 = 33 / 8 := by norm_num [gammaTailBound]
  linarith

end Erdos796
