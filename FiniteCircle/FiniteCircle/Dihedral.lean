import FiniteCircle.CodeComposition
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Algebra.GroupWithZero.WithZero

namespace FiniteCircle
namespace Circle
open DihedralGroup

variable {A : Circle}

abbrev Seed (A : Circle) := {a : A.space // a.val % 2 = 0}

/-- Divide an even vertex by two before reducing modulo m. -/
def coord (a : A.Seed) : ZMod A.m := ((a.val.val / 2 : ℤ) : ZMod A.m)

def vertex (A : Circle) (i : ZMod A.m) : A.Seed :=
  have : NeZero A.m := ⟨by have := A.large; omega⟩
  ⟨⟨2 * (i.val : ℤ), by omega, by unfold len; have := ZMod.val_lt i; omega⟩,
    by change (2 * (i.val : ℤ)) % 2 = 0; omega⟩

theorem coord_vertex (i : ZMod A.m) : coord (vertex A i) = i := by
  have : NeZero A.m := ⟨by have := A.large; omega⟩
  change ((2 * (i.val : ℤ) / 2 : ℤ) : ZMod A.m) = i
  rw [Int.mul_ediv_cancel_left _ (by decide), Int.cast_natCast, ZMod.natCast_zmod_val]

theorem vertex_coord (a : A.Seed) : vertex A (coord a) = a := by
  have : NeZero A.m := ⟨by have := A.large; omega⟩
  apply Subtype.ext
  apply Crown.ext'
  change 2 * (((((a.val.val / 2 : ℤ) : ZMod A.m)).val : ℕ) : ℤ) = a.val.val
  have h := a.val.lt_len
  unfold len at h
  have := a.val.nonneg
  have := a.property
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem coord_comp (g f : A.Boundary A) :
    coord (boundaryComp g f).2 = coord g.2 + (sign g.1.val : ZMod A.m) * coord f.2 := by
  have h : g.2.val.val + sign g.1.val * f.2.val.val =
      2 * (g.2.val.val / 2 + sign g.1.val * (f.2.val.val / 2)) := by
    have := g.2.property
    have := f.2.property
    rcases sign_cases g.1.val with h | h <;> rw [h] <;> omega
  change ((((g.2.val.val + sign g.1.val * f.2.val.val) % (2 * (A.m : ℤ))) / 2 : ℤ) :
    ZMod A.m) = _
  rw [h, Int.mul_emod_mul_of_pos _ _ (by decide), Int.mul_ediv_cancel_left _ (by decide),
    ZMod.intCast_mod, Int.cast_add, Int.cast_mul]
  rfl

/-- In Mathlib sr i acts by x ↦ -x-i, so a negative slope with seed a
has index -a in half-vertex coordinates. -/
def symmetry (a : A.Boundary A) : DihedralGroup A.m :=
  if a.1.val then r (coord a.2) else sr (-coord a.2)

def boundaryOf (A : Circle) : DihedralGroup A.m → A.Boundary A
  | r i => (⟨true, dvd_refl _⟩, vertex A i)
  | sr i => (⟨false, dvd_refl _⟩, vertex A (-i))

theorem symmetry_boundaryOf (i : DihedralGroup A.m) : symmetry (boundaryOf A i) = i := by
  cases i <;> simp [boundaryOf, symmetry, coord_vertex]

theorem boundaryOf_symmetry (a : A.Boundary A) : boundaryOf A (symmetry a) = a := by
  rcases a with ⟨⟨s, hs⟩, a⟩
  cases s <;> simp [symmetry, boundaryOf, vertex_coord]

theorem symmetry_comp (g f : A.Boundary A) :
    symmetry (boundaryComp g f) = symmetry g * symmetry f := by
  unfold symmetry
  rw [coord_comp]
  rw [show (boundaryComp g f).1.val = (g.1.val == f.1.val) from rfl]
  cases g.1.val <;> cases f.1.val <;> simp [sign] <;> ring

def nullCode (A : Circle) : A.Code A :=
  .inl ⟨0, by have := A.pos; simp [this]⟩

theorem strict_self_zero (k : {k : ℤ // -A.len < A.len * k ∧ A.len * k < A.len}) :
    k.val = 0 := by
  have u : A.len * k.val < A.len * 1 := by simpa using k.property.2
  have l : A.len * (-1) < A.len * k.val := by simpa using k.property.1
  have := (mul_lt_mul_iff_right₀ A.pos).mp u
  have := (mul_lt_mul_iff_right₀ A.pos).mp l
  omega

def toZero (A : Circle) : A.Code A → WithZero (DihedralGroup A.m)
  | .inl _ => 0
  | .inr a => ↑(symmetry a)

def fromZero (A : Circle) : WithZero (DihedralGroup A.m) → A.Code A :=
  WithZero.recZeroCoe (nullCode A) (fun i => .inr (boundaryOf A i))

def codeEquiv (A : Circle) : A.Code A ≃ WithZero (DihedralGroup A.m) where
  toFun := toZero A
  invFun := fromZero A
  left_inv := by
    intro x
    cases x with
    | inl k => exact congrArg Sum.inl (Subtype.ext (strict_self_zero (A := A) k).symm)
    | inr a => exact congrArg Sum.inr (boundaryOf_symmetry a)
  right_inv := by
    intro i
    induction i using WithZero.recZeroCoe with
    | zero => rfl
    | coe i => exact congrArg WithZero.coe (symmetry_boundaryOf (A := A) i)

theorem toZero_comp (g f : A.Code A) :
    toZero A (compose g f) = toZero A g * toZero A f := by
  cases f with
  | inl k => exact (mul_zero _).symm
  | inr a =>
    cases g with
    | inl k => exact (zero_mul _).symm
    | inr b => exact (congrArg WithZero.coe (symmetry_comp b a)).trans (WithZero.coe_mul _ _)

noncomputable def endEquiv (A : Circle) :
    TopClasses A.space A.space ≃* WithZero (DihedralGroup A.m) where
  toEquiv := (realize A A).symm.trans (codeEquiv A)
  map_mul' := by
    intro g f
    obtain ⟨g, rfl⟩ := (realize A A).surjective g
    obtain ⟨f, rfl⟩ := (realize A A).surjective f
    change codeEquiv A ((realize A A).symm (topComp _ _)) = _
    rw [← realize_comp, Equiv.symm_apply_apply]
    change _ = codeEquiv A ((realize A A).symm (realize A A g)) * codeEquiv A ((realize A A).symm (realize A A f))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact toZero_comp g f

theorem endEquiv_realize (f : A.Code A) :
    endEquiv A (realize A A f) = toZero A f := by
  change codeEquiv A ((realize A A).symm _) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem dihedral_order (A : Circle) : Nat.card (DihedralGroup A.m) = 2 * A.m :=
  DihedralGroup.nat_card

theorem endEquiv_zero_iff (f : TopClasses A.space A.space) :
    endEquiv A f = 0 ↔ classDegree A A f = 0 := by
  obtain ⟨c, rfl⟩ := (realize A A).surjective f
  rw [endEquiv_realize, classDegree_realize]
  cases c with
  | inl k => rw [degree_strict, strict_self_zero (A := A) k]; exact iff_of_true rfl rfl
  | inr a =>
    refine iff_of_false WithZero.coe_ne_zero ?_
    intro h
    have e := scaled (A := A) (B := A) (.inr a)
    rw [h, mul_zero] at e
    unfold reprMap at e
    rw [codeMap_increment] at e
    change sign a.1.val * A.len = 0 at e
    have := A.pos
    rcases sign_cases a.1.val with hs | hs <;> rw [hs] at e <;> omega

def constantClass (x : A.space) : TopClasses A.space A.space :=
  Quotient.mk (topSetoid A.space A.space) (ContinuousMap.const _ x)

/-- Zero is the class of a constant continuous map. -/
theorem endEquiv_const (x : A.space) :
    endEquiv A (constantClass x) = 0 := by
  rw [endEquiv_zero_iff]
  let f := asOrder (ContinuousMap.const A.space x)
  have h : lift A.pos f = fun _ => x.val := by
    apply same_increments
    · intro i
      rw [lift_succ]
      have e : steps A.pos f i = 0 := by
        change delta A.len x.val x.val = 0
        simp [delta]
      rw [e]
      ring
    · exact integrate_zero _ _
  change winding A.pos f = 0
  unfold winding increment
  rw [h]
  change (x.val - x.val) / A.len = 0
  simp

theorem zero_iff_constant (f : TopClasses A.space A.space) (x : A.space) :
    classDegree A A f = 0 ↔
      f = constantClass x := by
  rw [← endEquiv_zero_iff, ← endEquiv_const x, (endEquiv A).injective.eq_iff]

end Circle

noncomputable def modelEndEquiv (X : CircleModel) :
    TopClasses X.carrier X.carrier ≃* WithZero (DihedralGroup X.core.m) :=
  (topCoreEnd X.comparison).trans (Circle.endEquiv X.core)

/-- Export both the bijection and the multiplicative law for the actual
topological quotient, including nonminimal models. -/
theorem modelEnd_spec (X : CircleModel) :
    Function.Bijective (modelEndEquiv X) ∧
    modelEndEquiv X 1 = 1 ∧
    ∀ g f, modelEndEquiv X (topComp g f) = modelEndEquiv X g * modelEndEquiv X f :=
  ⟨(modelEndEquiv X).bijective, map_one _, fun g f => map_mul (modelEndEquiv X) g f⟩

end FiniteCircle
