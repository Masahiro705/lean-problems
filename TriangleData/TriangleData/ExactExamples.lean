module

public import TriangleData.ExactBridge

@[expose] public section
namespace TriangleData.Exact

theorem equilateral_no_rational : rationalCoords? 1 1 1 = none := by decide +kernel
theorem triangle_556 : rationalCoords? 5 5 6 = some (3,4) := by decide +kernel
theorem triangle_234 : rationalCoords? 2 3 4 = none := by decide +kernel
theorem flat_112 : rationalCoords? 1 1 2 = none := by decide +kernel
theorem invalid_113 : rationalCoords? 1 1 3 = none := by decide +kernel
theorem valid_556_cos : checkInt 5 5 6 (3/5) (3/5) (7/25) = true := by decide +kernel
theorem invalid_556_cos : checkInt 5 5 6 (3/5) (3/5) (8/25) = false := by decide +kernel

theorem negative_side : rationalCoords? (-5) 5 6 = none := by decide +kernel

theorem equilateral_valid_cos : checkInt 1 1 1 (1/2) (1/2) (1/2) = true := by decide +kernel

theorem triangle_556_realizes :
    (⟨0,6,⟨3,4⟩⟩ : Triangle).Realizes (arccosData 5 5 6 (3/5) (3/5) (7/25)) :=
  rationalCoords_realizes valid_556_cos triangle_556

end TriangleData.Exact
