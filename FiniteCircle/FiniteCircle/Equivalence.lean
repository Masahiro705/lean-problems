import FiniteCircle.CodeComposition
import Mathlib.CategoryTheory.Equivalence

namespace FiniteCircle
namespace CircleModel
open CategoryTheory

/-- Classify all hom-sets at once, using one fixed comparison per object. -/
noncomputable def classificationFunctor : CircleModel ⥤ Circle where
  obj X := X.core
  map {X Y} f := encode X Y f
  map_id := encode_id
  map_comp := encode_comp

theorem classification_equivalence : classificationFunctor.IsEquivalence where
  faithful := ⟨fun {X Y} => (encode X Y).injective⟩
  full := ⟨fun {X Y} => (encode X Y).surjective⟩
  essSurj := Functor.essSurj_of_surj (fun A => ⟨A.model, rfl⟩)

noncomputable def windingNumber {X Y : CircleModel} (f : X ⟶ Y) : ℤ :=
  Circle.degree (encode X Y f)

theorem windingNumber_id (X : CircleModel) : windingNumber (𝟙 X) = 1 := by
  unfold windingNumber
  rw [encode_id]
  change 1 * X.core.len / X.core.len = 1
  rw [one_mul, Int.ediv_self X.core.pos.ne']

theorem windingNumber_comp {X Y Z : CircleModel} (f : X ⟶ Y) (g : Y ⟶ Z) :
    windingNumber (f ≫ g) = windingNumber g * windingNumber f := by
  unfold windingNumber
  rw [encode_comp, Circle.degree_comp]

end CircleModel
end FiniteCircle
