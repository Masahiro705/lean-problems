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

/-- Computing each prefix from the previous one lets the kernel reuse the counts. -/
def bitCount (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => bitCount bits n + (bits.testBit n).toNat

theorem bitCount_eq (bits n : ℕ) :
    bitCount bits n = Nat.count (fun r => bits.testBit r = true) n := by
  induction n with
  | zero => simp [bitCount]
  | succ n ih =>
    rw [bitCount, ih, Nat.count_succ]
    cases bits.testBit n <;> simp

def gridBound (D bits j : ℕ) : ℕ :=
  bitCount bits (j + 1) + D.choose 2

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
  rw [gridBound, bitCount_eq, Nat.count_eq_card_filter_range]
  simpa only [positiveIcc, Nat.card_Icc, Nat.add_sub_cancel] using hb

/-- Construct each bit set in increasing order, inserting j exactly
when the earlier right factors do not cover j. Only coverage matters.
The following certificates can be regenerated with scripts/upper.py. -/
def bits₂ : ℕ :=
  0x2bbbabbbabbbabababbbabababbbabababbbabbbabbbabababbbabababbbabababbbabbbabbbabababbbabababbbabababbbabbbabbbabababbbabbbabbbabababbbabbbabbbabababbbabababbbabababbbabbbabbbabababbbaba
def bits₄ : ℕ :=
  0x3e28fa9e2ae29e28b2ae38ea9a38f28ea8e2be38fa8a2ae29eb8b29e38ea9e2af28e28b2be38fa8a2ae29eb8f2ae38e29a3af29ea8a29e28fa8e2ae29e38b2ae28ea9a28f28ea8a2be28f28a2ae29ea8b2ae38fa9e3af28e28a2be2
def bits₆ : ℕ :=
  0x3a283fba22a08a3c92a22abb1a28bac8a8279a28b99aaa8292e8a31a08a3d82ab6aa20b1aaacba8268a21a88bbe82823ba22b28a2c83926aab8a0aaad82837aa20a99aac938aeaa33a18bbc83a27bab0b1ba2c9a9228a20a28abf82
def primeBits : ℕ :=
  0x808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem covers₂ : Covers 729 2 bits₂ := by decide +kernel
theorem covers₄ : Covers 729 4 bits₄ := by decide +kernel
theorem covers₆ : Covers 729 6 bits₆ := by decide +kernel

/-- Only a lower bound for π is needed. Any subset of primes is sufficient. -/
theorem primeBits_check : ∀ j : Fin 730, primeBits.testBit j.val = true →
    2 ≤ j.val ∧ ∀ d : Fin 26, d.val + 2 ≤ j.val.sqrt → ¬ d.val + 2 ∣ j.val := by
  decide +kernel

end

theorem primeBits_le {j : ℕ} (hj : j ≤ 729) :
    bitCount primeBits (j + 1) ≤ Nat.primeCounting j := by
  rw [bitCount_eq, Nat.primeCounting, Nat.primeCounting']
  apply Nat.count_mono_left
  intro n hn h
  obtain ⟨hn₂, hnd⟩ := primeBits_check ⟨n, by omega⟩ h
  refine Nat.prime_def_le_sqrt.mpr ⟨hn₂, ?_⟩
  intro d hd hds
  have hs : n.sqrt < 28 := by
    by_contra! hge
    have : 28 * 28 ≤ n := Nat.le_sqrt.mp hge
    omega
  have heq : (⟨d - 2, by omega⟩ : Fin 26).val + 2 = d := by
    change d - 2 + 2 = d
    omega
  have hh := hnd ⟨d - 2, by omega⟩
  rw [heq] at hh
  exact hh hds

def cap (j : ℕ) : ℕ :=
  min j (min (gridBound 2 bits₂ j) (min (gridBound 4 bits₄ j) (gridBound 6 bits₆ j)))

theorem card_le_cap {U : ℕ → Finset ℕ} (hU : CompatiblePrefix 729 U)
    {j : ℕ} (hj : j ≤ 729) : (U j).card ≤ cap j := by
  have hsub := hU.1 j hj
  have hrep := hU.2 j hj j hj
  have hcard : (U j).card ≤ j := by
    simpa [positiveIcc] using Finset.card_le_card hsub
  exact le_min hcard (le_min (card_le_gridBound covers₂ hj hsub hrep)
    (le_min (card_le_gridBound covers₄ hj hsub hrep)
      (card_le_gridBound covers₆ hj hsub hrep)))

def upperTerm (k : ℕ) : ℚ :=
  Certificate.cofactorWeight (k + 1) * ((cap (k + 1) : ℚ) - 1 - bitCount primeBits (k + 1 + 1))

theorem cofactorTerm_le_upperTerm {U : ℕ → Finset ℕ} (hU : CompatiblePrefix 729 U)
    {k : ℕ} (hk : k < 729) : cofactorTerm U k ≤ (upperTerm k : ℝ) := by
  have hcard : ((U (k + 1)).card : ℝ) ≤ cap (k + 1) := by
    exact_mod_cast card_le_cap hU hk
  have hprime : (bitCount primeBits (k + 1 + 1) : ℝ) ≤ Nat.primeCounting (k + 1) := by
    exact_mod_cast primeBits_le hk
  rw [cofactorTerm, upperTerm, Rat.cast_mul, ← cofactorWeight_eq_ratCast]
  apply mul_le_mul_of_nonneg_left _ (cofactorWeight_nonneg _)
  simp only [excess, excessInt, Int.cast_sub, Int.cast_one, Int.cast_natCast,
    Rat.cast_sub, Rat.cast_one, Rat.cast_natCast]
  linarith

def accumulated : ℕ → ℚ
  | 0 => 0
  | k + 1 => accumulated k + upperTerm k

theorem accumulated_eq (n : ℕ) : accumulated n = ∑ k ∈ Finset.range n, upperTerm k := by
  induction n with
  | zero => simp [accumulated]
  | succ n ih => rw [accumulated, ih, Finset.sum_range_succ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem upperTerm_sum : (∑ k ∈ Finset.range 729, upperTerm k) < (11 / 8 : ℚ) := by
  rw [← accumulated_eq]
  decide +kernel

end UpperCertificate

open UpperCertificate

theorem Gamma_lt_31_div_8 : Gamma < 31 / 8 := by
  have hbound : ∀ U : ℕ → Finset ℕ, CompatiblePrefix 729 U →
      (∑ k ∈ Finset.range 729, cofactorTerm U k) ≤
        ((∑ k ∈ Finset.range 729, upperTerm k : ℚ) : ℝ) := by
    intro U hU
    rw [Rat.cast_sum]
    exact Finset.sum_le_sum fun k hk => cofactorTerm_le_upperTerm hU (Finset.mem_range.mp hk)
  have h₁ := Gamma_le_prefix_bound_add_tail (by decide : 0 < 729) hbound
  have h₂ : ((∑ k ∈ Finset.range 729, upperTerm k : ℚ) : ℝ) < 11 / 8 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr upperTerm_sum
    push_cast at h ⊢
    exact h
  have h₃ : gammaTailBound 729 = 5 / 2 := by norm_num [gammaTailBound]
  linarith

end Erdos796
