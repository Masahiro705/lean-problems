import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.SetTheory.Cardinal.Finite

/-! The ordered coprime factorizations of a nonzero integer in absolute value. -/

namespace GaussSecond.ClassicalProof

/-- An ordered factorization in which each prime power lies entirely on one side. -/
abbrev Unitary (n : ℕ) := {p : ℕ × ℕ // p.1*p.2=n ∧ p.1.Coprime p.2}

private def selectPrimes {n : ℕ} (hn : n ≠ 0) (P : Unitary n) :
    ↥n.primeFactors.powerset :=
  ⟨P.val.1.primeFactors, Finset.mem_powerset.mpr
    (Nat.primeFactors_mono ⟨P.val.2, P.property.1.symm⟩ hn)⟩

private theorem unitary_dvd {n : ℕ} (hn : n ≠ 0) {P Q : Unitary n}
    (h : selectPrimes hn P = selectPrimes hn Q) : P.val.1 ∣ Q.val.1 := by
  have h1 : P.val.1 ≠ 0 := left_ne_zero_of_mul (P.property.1.trans_ne hn)
  have h2 : Q.val.2 ≠ 0 := right_ne_zero_of_mul (Q.property.1.trans_ne hn)
  have hc : P.val.1.Coprime Q.val.2 := by
    apply (Nat.disjoint_primeFactors h1 h2).mp
    rw [show P.val.1.primeFactors = Q.val.1.primeFactors from congrArg Subtype.val h]
    exact Q.property.2.disjoint_primeFactors
  apply hc.dvd_of_dvd_mul_right
  rw [Q.property.1]
  exact ⟨P.val.2,P.property.1.symm⟩

private theorem select_injective {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (selectPrimes hn) := by
  intro P Q h
  have h1 := dvd_antisymm (unitary_dvd hn h) (unitary_dvd hn h.symm)
  have hp : P.val.1 ≠ 0 := left_ne_zero_of_mul (P.property.1.trans_ne hn)
  refine Subtype.ext (Prod.ext h1 (mul_left_cancel₀ hp ?_))
  rw [P.property.1, h1,Q.property.1]

theorem unitary_finite {n : ℕ} (hn : n ≠ 0) : Finite (Unitary n) :=
  Finite.of_injective _ (select_injective hn)

private theorem selected_power_support {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    (∏ p ∈ s, p ^ n.factorization p) ≠ 0 ∧
      (∏ p ∈ s, p ^ n.factorization p).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    obtain ⟨hP,hd,hn⟩ := Nat.mem_primeFactors.mp (hs (Finset.mem_insert_self p s))
    obtain ⟨hne,he⟩ := ih ((Finset.subset_insert p s).trans hs)
    have hn' := pow_ne_zero (n.factorization p) hP.ne_zero
    rw [Finset.prod_insert hp]
    refine ⟨mul_ne_zero hn' hne,?_⟩
    rw [Nat.primeFactors_mul hn' hne, he,
      Nat.primeFactors_prime_pow (hP.factorization_pos_of_dvd hn hd).ne' hP]
    simp

private theorem select_surjective {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (selectPrimes hn) := by
  rintro ⟨s,hs⟩
  have hsub := Finset.mem_powerset.mp hs
  obtain ⟨ha,he⟩ := selected_power_support hsub
  obtain ⟨hb,hf⟩ := selected_power_support
    (show n.primeFactors \ s ⊆ n.primeFactors from Finset.sdiff_subset)
  have hc := (Nat.disjoint_primeFactors ha hb).mp (by rw [he,hf]; exact Finset.disjoint_sdiff)
  have hm : (∏ p ∈ s, p ^ n.factorization p) *
      (∏ p ∈ n.primeFactors \ s, p ^ n.factorization p) = n := by
    rw [mul_comm, Finset.prod_sdiff hsub]
    exact (Nat.prod_primeFactors_pow_factorization hn).symm
  exact ⟨⟨(_, _),hm,hc⟩,Subtype.ext he⟩

/-- Assign each different prime of n to the first or the second factor. -/
theorem unitary_card {n : ℕ} (hn : n ≠ 0) :
    Nat.card (Unitary n) = 2 ^ n.primeFactors.card := by
  let e := Equiv.ofBijective (selectPrimes hn) ⟨select_injective hn, select_surjective hn⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset]

end GaussSecond.ClassicalProof
