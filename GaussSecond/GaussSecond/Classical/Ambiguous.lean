import GaussSecond.Classical.Group
import GaussSecond.Classical.Fiber
import GaussSecond.Classical.Labels
import GaussSecond.Counting

/-!
# Arts. 258–261 for every nonsquare determinant

There are two marked reflections per ambiguous class in the definite case
and four in the indefinite case, using both signs for the fixed line.
The product of two coprime factors records the choice of a full prime
power at each prime. A second type of reflection contributes the correction
at 2. No squarefreeness assumption is made.
-/
namespace GaussSecond.ClassicalProof
variable {D : ℤ} [hd : Fact (∀ z : ℤ, z^2 ≠ D)]

abbrev Ambiguous (D : ℤ) [Fact (∀ z : ℤ, z^2 ≠ D)] :=
  {C : Classes D // C^2 = 1}

def forgetMark (N : Normal D) : Ambiguous D := by
  refine ⟨cls N.val, (two_torsion_iff _).mpr ?_⟩
  rcases N.property with h|h
  · exact ⟨mirror 0, by decide, mirror_act _ (by rw [h]; ring)⟩
  · exact ⟨mirror 1, by decide, mirror_act _ (by rw [h]; ring)⟩

theorem marks_per_class (C : Ambiguous D) :
    Nonempty ({N : Normal D // forgetMark N = C} ≃ Fin (if 0 < D then 4 else 2)) := by
  obtain ⟨F,hF⟩ := cls_surj D C.val
  have h : cls F ^ 2 = 1 := hF.symm ▸ C.property
  obtain ⟨R,hR,he⟩ := (two_torsion_iff _).mp h
  obtain ⟨e⟩ := normal_fiber hd.out F R hR he
  refine ⟨(Equiv.subtypeEquivRight fun N => ?_).trans e⟩
  rw [Subtype.ext_iff]
  change cls N.val = C.val ↔ _
  rw [← hF, eq_comm, cls_eq]

theorem count_by_classes :
    Nat.card (Normal D) = Nat.card (Ambiguous D) * (if 0 < D then 4 else 2) := by
  let e := (Equiv.sigmaFiberEquiv (forgetMark (D:=D))).symm.trans
    ((Equiv.sigmaCongrRight fun C => (marks_per_class C).some).trans (Equiv.sigmaEquivProd _ _))
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fin]

/-- The doubled number of ambiguous classes, with no subtraction at ω=0. -/
def characterCount (D : ℤ) : ℕ :=
  2 ^ D.natAbs.primeFactors.card * (if D%4 = 3 ∨ 8 ∣ D then 2 else 1)

/-- Art. 258. The number of ambiguous proper classes, including D = −1. -/
theorem ambiguous_count : 2 * Nat.card (Ambiguous D) = characterCount D := by
  have h := (count_by_classes (D:=D)).symm.trans (normal_count hd.out)
  unfold characterCount
  rw [mul_assoc] at h
  by_cases hD : 0 < D <;> simp only [hD, ↓reduceIte, one_mul] at h <;> omega

/-- Art. 261 applied to the actual group of proper classes. -/
theorem genus_limit {A : Type*} [CommGroup A] (χ : Classes D →* A)
    (hχ : ∀ x, χ x ^ 2 = 1) :
    2 * Nat.card (Set.range χ) ≤ characterCount D := by
  rw [← ambiguous_count]
  exact Nat.mul_le_mul_left 2 (GaussSecond.genus_bound χ hχ)

/-- A homomorphism with at most one value agrees everywhere with its value at 1. -/
theorem trivial_of_limit {G A : Type*} [Group G] [Group A] [Finite G]
    (χ : G →* A) (h : Nat.card (Set.range χ) ≤ 1) (x : G) : χ x = 1 := by
  let := Fintype.ofFinite (Set.range χ)
  rw [Nat.card_eq_fintype_card] at h
  have := Fintype.card_le_one_iff_subsingleton.mp h
  exact congrArg Subtype.val (Subsingleton.elim
    (⟨χ x,x,rfl⟩ : Set.range χ) (⟨1,1,map_one χ⟩ : Set.range χ))

end GaussSecond.ClassicalProof
