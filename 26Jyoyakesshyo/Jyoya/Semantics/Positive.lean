import Jyoya.Problem4

/-!
# Problem 4. The functional equation in real coordinates

Keep the positive domain and codomain while expressing each arithmetic operation
in ℝ. The resulting equation determines the function itself uniquely.
-/

namespace Jyoya.Problem4

/-- Every arithmetic operation occurs in ℝ. Each call to f receives a
positive argument, witnessed by the proof in its second component. -/
def RealEquation (f : PosReal → PosReal) : Prop :=
  ∀ (x y : ℝ) (hx : 0 < x) (hy : 0 < y),
    (f ⟨(f ⟨x,hx⟩).val + y/x,
      add_pos (f ⟨x,hx⟩).property (div_pos hy hx)⟩).val +
    (f ⟨(f ⟨x,hx⟩).val + 1/(x*y),
      add_pos (f ⟨x,hx⟩).property (div_pos one_pos (mul_pos hx hy))⟩).val =
    (f (f ⟨x*y, mul_pos hx hy⟩)).val / y

private theorem as_div (x y : PosReal) :
    x/y = ⟨x.val / y.val, div_pos x.property y.property⟩ := by
  rw [div_eq_mul_inv]
  exact Subtype.ext (div_eq_mul_inv x.val y.val).symm

theorem equation_iff (f : PosReal → PosReal) :
    (∀ x y, f (f x + y / x) + f (f x + 1 / (x * y)) = f (f (x * y)) / y) ↔
    RealEquation f := by
  constructor
  · intro h x y hx hy
    specialize h ⟨x,hx⟩ ⟨y,hy⟩
    rw [as_div, as_div, as_div] at h
    exact congrArg Subtype.val h
  · intro h x y
    apply Subtype.ext
    rw [as_div, as_div, as_div]
    exact h x y x.property y.property

theorem solution_exact (f : PosReal → PosReal) :
    RealEquation f ↔ f = fun x => 1/x := by
  rw [← equation_iff, solution]
  exact ⟨funext, fun he x => congrFun he x⟩

theorem solution_values (f : PosReal → PosReal) :
    RealEquation f ↔ ∀ (x : ℝ) (hx : 0 < x), (f ⟨x,hx⟩).val = 1/x := by
  rw [solution_exact]
  constructor
  · rintro rfl x hx
    change (1 / (⟨x,hx⟩ : PosReal)).val = 1/x
    rw [as_div]
    rfl
  · intro h
    funext x
    apply Subtype.ext
    rw [as_div]
    exact h x x.property

theorem unique_solution : ∃! f : PosReal → PosReal, RealEquation f :=
  ⟨_, (solution_exact _).mpr rfl, fun f => (solution_exact f).mp⟩

end Jyoya.Problem4
