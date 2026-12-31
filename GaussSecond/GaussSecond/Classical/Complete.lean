import GaussSecond.Classical.Genus
import GaussSecond.Classical.Dyadic
import GaussSecond.Classical.Ambiguous
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Complete characters and the bound of article 261

A complete character records the sign at each odd ramified prime and the
admissible independent signs at 2. At a multiple of eight, the two kernels
{1,5} and {1,7} suffice. The kernel {1,3} gives their product.
-/

noncomputable section
namespace GaussSecond.ClassicalProof

def oddPlaces (D : ℤ) := D.natAbs.primeFactors.erase 2

def dyadicPlaces (D : ℤ) : Finset ℤ :=
  if 8 ∣ D then {5,7}
  else if D%4 = 0 ∨ D%4 = 3 then {5}
  else if D%8 = 2 then {7}
  else if D%8 = 6 then {3}
  else ∅

/-- All candidate sign vectors, before checking which ones are realized. -/
abbrev CharacterVector (D : ℤ) := (↥(oddPlaces D) → ℤˣ) × (↥(dyadicPlaces D) → ℤˣ)

variable {D : ℤ}

theorem mem_dyadicPlaces {t : ℤ} :
    t ∈ dyadicPlaces D ↔ Dyadic D t ∧ ¬(t = 3 ∧ 8 ∣ D) := by
  unfold dyadicPlaces Dyadic
  split_ifs <;> simp only [Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,false_iff] <;> omega

private lemma odd_count (hD : D ≠ 0) :
    (oddPlaces D).card + (if 2 ∣ D then 1 else 0) = D.natAbs.primeFactors.card := by
  have he : 2 ∈ D.natAbs.primeFactors ↔ 2 ∣ D := by
    rw [Nat.mem_primeFactors,← Int.natCast_dvd,Int.natAbs_ne_zero]
    norm_num [hD,Nat.prime_two]
  unfold oddPlaces
  by_cases h : 2 ∣ D
  · rw [ite_eq_left h,Finset.card_erase_add_one (he.mpr h)]
  · rw [ite_eq_right h,Finset.erase_eq_of_notMem (he.not.mpr h),add_zero]

private lemma dyadic_count (D : ℤ) :
    (dyadicPlaces D).card = (if 2 ∣ D then 1 else 0) +
      (if D%4=3 ∨ 8 ∣ D then 1 else 0) := by
  unfold dyadicPlaces
  split_ifs <;> norm_num <;> omega

/-- The number n of formal combinations in Gauss's notation. -/
theorem character_vector_card (hD : D ≠ 0) :
    Nat.card (CharacterVector D) = characterCount D := by
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fun]
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_units_int]
  rw [← pow_add,dyadic_count,← add_assoc,odd_count hD,pow_add,characterCount]
  split <;> simp

theorem odd_place_prime (p : ↥(oddPlaces D)) : p.val.Prime :=
  Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp p.property).2

theorem odd_place_dvd (p : ↥(oddPlaces D)) : (p.val:ℤ) ∣ D :=
  Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp p.property).2)

variable [hD : Fact (∀ z : ℤ, z^2 ≠ D)]

private def oddComponent (p : ↥(oddPlaces D)) : Classes D →* ℤˣ :=
  let _ : Fact p.val.Prime := ⟨odd_place_prime p⟩
  character p.val (odd_place_dvd p)

private def evenComponent (t : ↥(dyadicPlaces D)) : Classes D →* ℤˣ :=
  dyadicCharacter (mem_dyadicPlaces.mp t.property).1

/-- The complete character is the tuple of individual characters on the
same proper class. -/
def completeCharacter (D : ℤ) [Fact (∀ z : ℤ, z^2 ≠ D)] : Classes D →* CharacterVector D :=
  (MonoidHom.pi (f := fun _ => ℤˣ) (oddComponent (D := D))).prod
    (MonoidHom.pi (f := fun _ => ℤˣ) (evenComponent (D := D)))

theorem complete_square (x : Classes D) : completeCharacter D x ^ 2 = 1 := by
  apply Prod.ext
  · funext p
    have : Fact p.val.Prime := ⟨odd_place_prime p⟩
    exact character_sq (odd_place_dvd p) x
  · funext t
    exact dyadicCharacter_sq (mem_dyadicPlaces.mp t.property).1 x

/-- Art. 261. At most half of the complete characters can occur. -/
theorem complete_limit :
    2 * Nat.card (Set.range (completeCharacter D)) ≤ Nat.card (CharacterVector D) := by
  have h : D ≠ 0 := by simpa [ne_comm] using hD.out 0
  rw [character_vector_card h]
  exact genus_limit (completeCharacter D) complete_square

end GaussSecond.ClassicalProof
