module

public import TriangleData.Basic

/-!
# Recovering the three side equations without an angle sum

Let x, y, z be the three cosine terms 2bc cos A, ... and X, Y, Z their
putative values b²+c²-a², ... . The quadratic test fixes their sum. The
sine ratios fix the differences of their squares. The resulting linear
system in x-X, y-Y, z-Z is nonsingular even at a weak triangle boundary.
This module only imports the definitions, independently of the earlier
implications between the triangle laws.
-/

@[expose] public section
noncomputable section
namespace TriangleData
open Real

private def pairs (x y z : ℝ) : ℝ := x * y + y * z + z * x

/-- The multiplier for one of the three residuals, expanded by elimination.
No individual factor such as x + X has to be cancelled. -/
private theorem cancel_one {x y z X Y Z : ℝ}
    (hs : x + y + z = X + Y + Z)
    (hy : x ^ 2 - X ^ 2 = y ^ 2 - Y ^ 2)
    (hz : x ^ 2 - X ^ 2 = z ^ 2 - Z ^ 2)
    (hp : 0 < pairs (x + X) (y + Y) (z + Z)) : x = X := by
  have e : (x - X) * pairs (x + X) (y + Y) (z + Z) = 0 := by
    unfold pairs
    linear_combination (y + Y) * (z + Z) * hs + (z + Z) * hy + (y + Y) * hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hp.ne')

/-- H is the Heron product in the application and E is the common positive
square. The multiplier is H + 3E plus half the sum of squared residuals. -/
private theorem rigidity {x y z X Y Z E : ℝ}
    (hs : x + y + z = X + Y + Z)
    (hh : 0 ≤ pairs X Y Z) (he : 0 < E)
    (hx : pairs X Y Z + X ^ 2 - x ^ 2 = E)
    (hy : pairs X Y Z + Y ^ 2 - y ^ 2 = E)
    (hz : pairs X Y Z + Z ^ 2 - z ^ 2 = E) :
    x = X ∧ y = Y ∧ z = Z := by
  have identity :
      2 * pairs (x + X) (y + Y) (z + Z) =
        2 * (pairs X Y Z + 3 * E) + (x - X) ^ 2 + (y - Y) ^ 2 + (z - Z) ^ 2 := by
    unfold pairs at hx hy hz ⊢
    linear_combination (x + y + z + 3 * (X + Y + Z)) * hs + 2 * hx + 2 * hy + 2 * hz
  have hp : 0 < pairs (x + X) (y + Y) (z + Z) := by
    linarith only [identity, hh, he, sq_nonneg (x - X), sq_nonneg (y - Y), sq_nonneg (z - Z)]
  have ex : x = X := cancel_one hs (by linarith only [hx, hy]) (by linarith only [hx, hz]) hp
  have ey : y = Y := by
    apply cancel_one (x := y) (y := z) (z := x) (X := Y) (Y := Z) (Z := X)
    · linarith only [hs]
    · linarith only [hy, hz]
    · linarith only [hy, hx]
    · unfold pairs at hp ⊢
      linarith only [hp]
  exact ⟨ex, ey, by linarith only [hs, ex, ey]⟩

/-- The signed Heron product, used purely as a polynomial identity. -/
private theorem heron_nonneg (d : Data) (h : d.Valid) (w : d.WeakTriangle) :
    0 ≤ pairs (d.b ^ 2 + d.c ^ 2 - d.a ^ 2)
      (d.c ^ 2 + d.a ^ 2 - d.b ^ 2) (d.a ^ 2 + d.b ^ 2 - d.c ^ 2) := by
  have g := mul_nonneg (mul_nonneg (add_pos (add_pos h.ha h.hb) h.hc).le
    (sub_nonneg.mpr w.1)) (mul_nonneg (sub_nonneg.mpr w.2.1) (sub_nonneg.mpr w.2.2))
  unfold pairs
  linear_combination g

private theorem common_square (a b c A : ℝ) :
    pairs (b ^ 2 + c ^ 2 - a ^ 2) (c ^ 2 + a ^ 2 - b ^ 2) (a ^ 2 + b ^ 2 - c ^ 2)
      + (b ^ 2 + c ^ 2 - a ^ 2) ^ 2 - (2 * b * c * cos A) ^ 2 =
        (2 * b * c * sin A) ^ 2 := by
  unfold pairs
  linear_combination -(2 * b * c) ^ 2 * sin_sq_add_cos_sq A

/-- The sine proportions, quadratic equality and weak triangle inequalities
give the full cosine system. In particular, no sum of angles occurs here. -/
theorem second_of_sine_quad_weak (d : Data) (h : d.Valid)
    (s : d.Sine) (q : d.Quad) (w : d.WeakTriangle) : d.Second := by
  have sa := sin_pos_of_pos_of_lt_pi h.hA h.hAπ
  have sb := sin_pos_of_pos_of_lt_pi h.hB h.hBπ
  have sc := sin_pos_of_pos_of_lt_pi h.hC h.hCπ
  have ab := (div_eq_div_iff sa.ne' sb.ne').mp s.1
  have bc := (div_eq_div_iff sb.ne' sc.ne').mp s.2
  have eab : 2 * d.b * d.c * sin d.A = 2 * d.c * d.a * sin d.B := by
    linear_combination -2 * d.c * ab
  have ebc : 2 * d.c * d.a * sin d.B = 2 * d.a * d.b * sin d.C := by
    linear_combination -2 * d.a * bc
  have he : 0 < (2 * d.b * d.c * sin d.A) ^ 2 :=
    sq_pos_of_pos (mul_pos (mul_pos (mul_pos two_pos h.hb) h.hc) sa)
  have ha := common_square d.a d.b d.c d.A
  have hb := common_square d.b d.c d.a d.B
  have hc := common_square d.c d.a d.b d.C
  rw [← eab] at hb
  rw [← ebc, ← eab] at hc
  obtain ⟨ea, eb, ec⟩ := rigidity
    (x := 2 * d.b * d.c * cos d.A) (y := 2 * d.c * d.a * cos d.B)
    (z := 2 * d.a * d.b * cos d.C)
    (by unfold Data.Quad at q; linear_combination -q)
    (heron_nonneg d h w) he ha
    (by unfold pairs at hb ⊢; linear_combination hb)
    (by unfold pairs at hc ⊢; linear_combination hc)
  exact ⟨by linarith only [ea], by linarith only [eb], by linarith only [ec]⟩

end TriangleData
