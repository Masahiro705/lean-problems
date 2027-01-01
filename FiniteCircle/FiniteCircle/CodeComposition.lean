import FiniteCircle.Composition
import FiniteCircle.HomotopyCategory

namespace FiniteCircle
namespace Circle

variable {A B C : Circle}

abbrev Boundary (A B : Circle) :=
  {_s : Bool // B.len ∣ A.len} × {a : B.space // a.val % 2 = 0}

def reprMap (f : A.Code B) : A.space →o B.space :=
  codeMap A.pos B.bound A.even B.even f

noncomputable def realize (A B : Circle) : A.Code B ≃ TopClasses A.space B.space :=
  (classCodes A.pos B.bound A.even B.even).trans topClassesEquiv

def degree (f : A.Code B) : ℤ := codeIncrement f / B.len

theorem repr_degree (f : A.Code B) : winding A.pos (reprMap f) = degree f := by
  unfold winding reprMap degree
  rw [codeMap_increment]

theorem scaled (f : A.Code B) : increment A.pos (reprMap f) = B.len * degree f := by
  rw [increment_eq _ B.bound A.even, repr_degree]

theorem degree_bound (f : A.Code B) : |B.len * degree f| ≤ A.len := by
  rw [← scaled]
  exact abs_le.mpr (increment_bounds A.pos B.bound A.even B.even _)

theorem degree_strict (k : {k : ℤ // -A.len < B.len * k ∧ B.len * k < A.len}) :
    degree (A := A) (B := B) (.inl k) = k.val :=
  Int.mul_ediv_cancel_left _ B.pos.ne'

theorem product_strict (f : A.Code B) (g : B.Code C)
    (h : |B.len * degree f| < A.len ∨ |C.len * degree g| < B.len) :
    -A.len < C.len * (degree g * degree f) ∧ C.len * (degree g * degree f) < A.len := by
  rw [← abs_lt, ← mul_assoc, abs_mul]
  have hf := degree_bound f
  rw [abs_mul, abs_of_pos B.pos] at hf
  rcases h with h | h
  · rw [abs_mul, abs_of_pos B.pos] at h
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (degree_bound g) (abs_nonneg _)) h
  · by_cases hz : degree f = 0
    · simpa [hz] using A.pos
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h (abs_pos.mpr hz)) hf

def boundaryComp (g : B.Boundary C) (f : A.Boundary B) : A.Boundary C :=
  (⟨g.1.val == f.1.val, dvd_trans g.1.property f.1.property⟩,
   ⟨res C.len C.pos (g.2.val.val + sign g.1.val * f.2.val.val), by
     rw [res_val, parity_mod C.even]
     have := g.2.property
     have := f.2.property
     rcases sign_cases g.1.val with h | h <;> rw [h] <;> omega⟩)

theorem sign_product (t s : Bool) : sign (t == s) = sign t * sign s := by
  cases t <;> cases s <;> decide

/-- Pure arithmetic on the existing classification codes. -/
def compose (g : B.Code C) (f : A.Code B) : A.Code C :=
  match f, g with
  | .inr a, .inr b => .inr (boundaryComp b a)
  | .inl k, y => .inl ⟨degree y * degree (A := A) (B := B) (.inl k),
      product_strict (A := A) (.inl k) y (Or.inl (by rw [degree_strict]; exact abs_lt.mpr k.property))⟩
  | .inr a, .inl l => .inl ⟨degree (A := B) (B := C) (.inl l) * degree (A := A) (B := B) (.inr a),
      product_strict (A := A) (B := B) (C := C) (.inr a) (.inl l)
        (Or.inr (by rw [degree_strict]; exact abs_lt.mpr l.property))⟩

def identity (A : Circle) : A.Code A :=
  .inr (⟨true, dvd_refl _⟩, ⟨res A.len A.pos 0, by simp⟩)

theorem realize_identity (A : Circle) : realize A A (identity A) = topId A.space := by
  have h : reprMap (identity A) = OrderHom.id := by
    apply OrderHom.ext
    funext a
    change res A.len A.pos (0 % A.len + 1 * a.val) = a
    rw [Int.zero_emod, zero_add, one_mul, res_self]
  change Quotient.mk (topSetoid _ _) (asContinuous (reprMap (identity A))) = _
  rw [h]
  rfl

theorem repr_boundary (g : B.Boundary C) (f : A.Boundary B) :
    (reprMap (A := B) (B := C) (.inr g)).comp (reprMap (A := A) (B := B) (.inr f)) =
      reprMap (A := A) (B := C) (.inr (boundaryComp g f)) := by
  have h := saturated_comp A.pos B.bound C.bound A.even B.even C.even
    (codeMap A.pos B.bound A.even B.even (.inr f))
    (codeMap B.pos C.bound B.even C.even (.inr g))
    (sign_cases f.1.val) (sign_cases g.1.val)
    (codeMap_increment _ _ _ _ _) (codeMap_increment _ _ _ _ _)
  obtain ⟨hi, hv⟩ := h
  unfold reprMap
  apply saturated_unique A.pos C.bound A.even C.even
  · rw [hi, ← sign_product]
    rcases sign_cases (g.1.val == f.1.val) with h | h <;> simp [h]
  · rw [hi, codeMap_increment]
    exact congrArg (· * A.len) (sign_product _ _).symm
  · rw [hv, codeMap_seed, codeMap_seed, codeMap_seed, mul_zero, add_zero]
    rfl

theorem repr_comp_increment (g : B.Code C) (f : A.Code B) :
    increment A.pos ((reprMap g).comp (reprMap f)) = C.len * (degree g * degree f) := by
  rw [increment_eq _ C.bound A.even, winding_comp _ B.bound C.bound A.even B.even C.even,
      repr_degree, repr_degree]

theorem realize_strict (g : B.Code C) (f : A.Code B)
    (h : -A.len < C.len * (degree g * degree f) ∧ C.len * (degree g * degree f) < A.len) :
    realize A C (.inl ⟨degree g * degree f, h⟩) =
      topComp (realize B C g) (realize A B f) := by
  apply Quotient.sound
  refine Fence.homotopic (f := codeMap A.pos C.bound A.even C.even
    (.inl ⟨degree g * degree f, h⟩)) (g := (reprMap g).comp (reprMap f)) ?_
  apply strict_class A.pos C.bound A.even C.even
  · rw [codeMap_increment]
    exact (repr_comp_increment g f).symm
  · rw [codeMap_increment]
    exact h

theorem realize_comp (g : B.Code C) (f : A.Code B) :
    realize A C (compose g f) = topComp (realize B C g) (realize A B f) := by
  cases f with
  | inl k => exact realize_strict g (.inl k) _
  | inr a =>
    cases g with
    | inl l => exact realize_strict (.inl l) (.inr a) _
    | inr b =>
      change Quotient.mk (topSetoid _ _) (asContinuous
        (reprMap (A := A) (B := C) (.inr (boundaryComp b a)))) = _
      rw [← repr_boundary]
      rfl

/-- The winding of a homotopy class is independent of its representative. -/
def classDegree (A B : Circle) (f : TopClasses A.space B.space) : ℤ :=
  Quotient.liftOn f (fun a => winding A.pos (asOrder a)) (by
    intro a b h
    have hf : Fence (asOrder a) (asOrder b) := fence_of_homotopic h
    unfold winding
    rw [increment_fence A.pos B.bound A.even hf])

theorem classDegree_comp (g : TopClasses B.space C.space) (f : TopClasses A.space B.space) :
    classDegree A C (topComp g f) = classDegree B C g * classDegree A B f := by
  induction g using Quotient.inductionOn with
  | _ b =>
    induction f using Quotient.inductionOn with
    | _ a =>
      exact winding_comp A.pos B.bound C.bound A.even B.even C.even (asOrder a) (asOrder b)

theorem classDegree_realize (f : A.Code B) : classDegree A B (realize A B f) = degree f :=
  repr_degree f

theorem degree_comp (g : B.Code C) (f : A.Code B) :
    degree (compose g f) = degree g * degree f := by
  rw [← classDegree_realize, realize_comp, classDegree_comp, classDegree_realize, classDegree_realize]

theorem compose_assoc {D : Circle} (h : C.Code D) (g : B.Code C) (f : A.Code B) :
    compose (compose h g) f = compose h (compose g f) := by
  apply (realize A D).injective
  simp only [realize_comp, topComp_assoc]

theorem compose_identity (f : A.Code B) : compose f (identity A) = f := by
  apply (realize A B).injective
  rw [realize_comp, realize_identity, topComp_id]

theorem identity_compose (f : A.Code B) : compose (identity B) f = f := by
  apply (realize A B).injective
  rw [realize_comp, realize_identity, topId_comp]

instance : CategoryTheory.Category.{0} Circle where
  Hom := Code
  id := identity
  comp f g := compose g f
  id_comp := compose_identity
  comp_id := identity_compose
  assoc f g h := (compose_assoc h g f).symm

end Circle

namespace CircleModel
open CategoryTheory
variable {X Y Z : CircleModel}

noncomputable def encode (X Y : CircleModel) : (X ⟶ Y) ≃ X.core.Code Y.core :=
  (topCoreClasses X.comparison Y.comparison).trans (Circle.realize X.core Y.core).symm

theorem encode_id (X : CircleModel) : encode X X (𝟙 X) = Circle.identity X.core := by
  apply (Circle.realize X.core X.core).injective
  change Circle.realize _ _ ((Circle.realize _ _).symm (topCoreClasses _ _ (topId X.carrier))) = _
  rw [Equiv.apply_symm_apply, topCore_id, Circle.realize_identity]

theorem encode_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    encode X Z (f ≫ g) = Circle.compose (encode Y Z g) (encode X Y f) := by
  apply (Circle.realize X.core Z.core).injective
  rw [Circle.realize_comp]
  simp only [encode, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact topCore_comp X.comparison Y.comparison Z.comparison g f

end CircleModel
end FiniteCircle
