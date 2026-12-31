import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Arts. 260–261. Counting genera by squaring

In a finite abelian class group, every square has as many square roots as
there are ambiguous classes (classes equal to their inverses). The classes
in the principal genus include all squares. Counting the fibers of the
genus character therefore bounds the number of represented genera by the
number of ambiguous classes.
-/

namespace GaussSecond

variable {C A : Type*} [CommGroup C] [CommGroup A]

/-- Division by one fixed preimage identifies a fiber with the kernel. -/
private noncomputable def fiberEquiv (f : C →* A) (y : Set.range f) :
    {x : C // f x = y.val} ≃ {x : C // f x = 1} where
  toFun x := ⟨x.val / y.property.choose,
    by rw [map_div, x.property, y.property.choose_spec, div_self']⟩
  invFun x := ⟨x.val * y.property.choose,
    by rw [map_mul, x.property, one_mul, y.property.choose_spec]⟩
  left_inv x := Subtype.ext (div_mul_cancel _ _)
  right_inv x := Subtype.ext (mul_div_cancel_right _ _)

/-- Count the classes by partitioning them into fibers over the actual image. -/
private theorem count_fibers (f : C →* A) :
    Nat.card C = Nat.card (Set.range f) * Nat.card {x : C // f x = 1} := by
  have e (y : Set.range f) :
      {x : C // Set.rangeFactorization f x = y} ≃ {x : C // f x = 1} :=
    (Equiv.subtypeEquivRight (fun _ => Subtype.ext_iff)).trans (fiberEquiv f y)
  rw [← Nat.card_prod]
  exact Nat.card_congr (((Equiv.sigmaFiberEquiv (Set.rangeFactorization f)).symm.trans
    (Equiv.sigmaCongrRight e)).trans (Equiv.sigmaEquivProd _ _))

/-- The number of square roots of a square is the number of ambiguous classes. -/
theorem square_fiber (a : C) :
    Nat.card {x : C // x ^ 2 = a ^ 2} = Nat.card {x : C // x ^ 2 = 1} :=
  Nat.card_congr (fiberEquiv (powMonoidHom 2 : C →* C) ⟨a^2, a, rfl⟩)

/-- Class number equals the number of squares times the number of
ambiguous classes. Here the first factor counts the image of squaring. -/
theorem square_count (C : Type*) [CommGroup C] :
    Nat.card C = Nat.card (Set.range fun x : C => x ^ 2) *
      Nat.card {x : C // x ^ 2 = 1} :=
  count_fibers (powMonoidHom 2 : C →* C)

/-- A system of quadratic characters on a finite abelian group takes at
most as many different values as the group has elements of order dividing 2. -/
theorem genus_bound [Finite C] (χ : C →* A) (hχ : ∀ x, χ x ^ 2 = 1) :
    Nat.card (Set.range χ) ≤ Nat.card {x : C // x ^ 2 = 1} := by
  have hs : (Set.range fun x : C => x ^ 2) ⊆ {x : C | χ x = 1} := by
    rintro _ ⟨x,rfl⟩
    exact (map_pow χ x 2).trans (hχ x)
  have hle := Nat.card_mono (Set.toFinite _) hs
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := Set.range fun x : C => x ^ 2))
  calc
    _ ≤ Nat.card (Set.range χ) * Nat.card {x : C // χ x = 1} :=
      Nat.mul_le_mul_left _ hle
    _ = Nat.card C := (count_fibers χ).symm
    _ = _ := (square_count C).trans (Nat.mul_comm _ _)

end GaussSecond
