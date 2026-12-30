-- Consolidated from FLTspeedrun proof-lines for lean-problems/FLT (Apache-2.0). See NOTICE.
module
import Mathlib.Algebra.Order.Floor.Semifield
public import FLT.ATG.Spectral.Rate.Upper

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-! Internal interval arithmetic lemmas for the rates tactic. -/

@[expose] public section
namespace OAI.NumberTheory.Beal.Rate.Ladder
open Real
/-- Lower and upper bounds, lower encoded by bounding the negative. -/
structure Box where
  l : U
  u : U
  deriving BEq, Inhabited

namespace Box
def any : Box := ⟨.any, .any⟩
def rung (i : ℤ) : Box := ⟨.neg i, .pos i⟩
def home (k : ℤ) := rung (k * res)
def zero : Box := ⟨.zero, .zero⟩
def one : Box := rung 0
def nn : Box := ⟨.zero, .any⟩
def inter (a b : Box) : Box := ⟨a.l.min b.l, a.u.min b.u⟩
def above (a : Box) : Box := ⟨a.l, .any⟩
def below (a : Box) : Box := ⟨.any, a.u⟩
def le (a b : Box) : Bool := a.u.nonpos b.l
def lt (a b : Box) : Bool := (a.u.add b.l).negative
def neg (a : Box) : Box := ⟨a.u, a.l⟩
def add (a b : Box) : Box := ⟨a.l.add b.l, a.u.add b.u⟩
def sub (a b : Box) : Box := add a (neg b)
def mul (a b : Box) : Box := ⟨U.mul a.l a.u b.u b.l, U.mul a.l a.u b.l b.u⟩
def inv (a : Box) : Box := ⟨U.inv a.u a.l, U.inv a.l a.u⟩
def div (a b : Box) : Box := mul a (inv b)
def max (a b : Box) : Box := ⟨a.l.min b.l, a.u.max b.u⟩
def abs (a : Box) : Box := (a.max a.neg).inter nn
def sq (a : Box) : Box := (a.mul a).inter nn
end Box

/-- Denotation. -/
def Fits (s : Rate) (x : ℝ) (a : Box) : Prop := a.l.B s (-x) ∧ a.u.B s x

-- Parameter order here fixed for direct proof term construction.
namespace Fits
variable (s : Rate)
theorem any (x) : Fits s x .any := ⟨trivial, trivial⟩
theorem zero : Fits s 0 .zero := ⟨(neg_zero (G := ℝ)).le, le_rfl⟩
theorem rung (i) : Fits s (L s i) (.rung i) := ⟨le_rfl, le_rfl⟩
theorem one : Fits s 1 .one := by rw [← L_zero s]; exact rung ..
theorem nn (x) (h : 0 ≤ x) : Fits s x .nn := ⟨neg_nonpos.mpr h, trivial⟩

variable {s}
theorem inter {x a b} (ha : Fits s x a) (hb : Fits s x b) : Fits s x (a.inter b) :=
  ⟨ha.1.min_same hb.1, ha.2.min_same hb.2⟩
theorem above {x y a} (hx : Fits s x a) (h : x ≤ y) : Fits s y a.above :=
  ⟨hx.1.mono (neg_le_neg h), trivial⟩
theorem below {x y a} (hy : Fits s y a) (h : x ≤ y) : Fits s x a.below := ⟨trivial, hy.2.mono h⟩
theorem le {x y a b} (hx : Fits s x a) (hy : Fits s y b) (h : a.le b) : x ≤ y := hx.2.nonpos hy.1 h
theorem lt {x y a b} (hx : Fits s x a) (hy : Fits s y b) (h : a.lt b) : x < y :=
  sub_neg.mp ((hx.2.add hy.1).negative h)
theorem neg {x a} (hx : Fits s x a) : Fits s (-x) a.neg := ⟨by rw [neg_neg]; exact hx.2, hx.1⟩
theorem add {x y a b} (hx : Fits s x a) (hy : Fits s y b) : Fits s (x+y) (a.add b) :=
  ⟨by rw [neg_add]; exact hx.1.add hy.1, hx.2.add hy.2⟩
theorem sub {x y a b} (hx : Fits s x a) (hy : Fits s y b) : Fits s (x-y) (a.sub b) := hx.add hy.neg
theorem mul {x y a b} (hx : Fits s x a) (hy : Fits s y b) : Fits s (x*y) (a.mul b) :=
  ⟨by rw [← mul_neg]; exact U.mul_B hx.1 hx.2 hy.neg.1 hy.neg.2,
   U.mul_B hx.1 hx.2 hy.1 hy.2⟩

theorem inv {x a} (hx : Fits s x a) : Fits s x⁻¹ a.inv :=
  ⟨by rw [← inv_neg]; exact U.inv_B hx.neg.1 hx.neg.2,
   U.inv_B hx.1 hx.2⟩

theorem div {x y a b} (hx : Fits s x a) (hy : Fits s y b) : Fits s (x/y) (a.div b) := hx.mul hy.inv
theorem max {x y a b} (hx : Fits s x a) (hy : Fits s y b) : Fits s (max x y) (a.max b) := by
  refine ⟨(hx.1.mono (neg_le_neg (le_max_left x y))).min_same
    (hy.1.mono (neg_le_neg (le_max_right ..))), ?_⟩
  rcases max_choice x y with h|h
  · rw [h]; exact hx.2.max_left
  · rw [h]; exact hy.2.max_right

theorem abs {x a} (hx : Fits s x a) : Fits s |x| a.abs :=
  (hx.max hx.neg).inter (nn _ _ (abs_nonneg x))
theorem sq {x a} (hx : Fits s x a) : Fits s (x^2) a.sq :=
  inter (by rw [pow_two]; exact hx.mul hx) (nn _ _ (sq_nonneg x))
theorem abs_back {x a} (hx : Fits s |x| a) : Fits s x ⟨a.u, a.u⟩ :=
  ⟨hx.2.mono (neg_le_abs _), hx.2.mono (le_abs_self _)⟩
end Fits

namespace Box
/-- Box for literals up to this scale. -/
def tiny : Box := ⟨.neg 0, .pos 1⟩
def lit (n : ℕ) : Box :=
  if n == 0 then .zero
  else if n == 1 then .one
  else if n ≤ 1000000000000000000000000000000 then tiny
  else ⟨.neg 0, .any⟩
end Box

namespace Fits
/-- a real cast for concise kernel expressions. -/
noncomputable def cast (n : ℕ) : ℝ := n
theorem natNN (s : Rate) (k : ℕ) : Fits s k .nn := nn _ _ (Nat.cast_nonneg _)
theorem lit (s : Rate) (n : ℕ) : Fits s n (Box.lit n) := by
  simp only [Box.lit, beq_iff_eq]
  split_ifs with h₀ h₁ h <;> simp
    [Fits, Box.zero, Box.one, Box.rung, Box.tiny, U.B, L_zero] <;> try grind
  have hn : (n : ℝ) ≤ 10^30 := by exact_mod_cast (show n ≤ 10^30 from h)
  have := hn.trans (L_one_big s)
  grind

theorem home (s : Rate) (k : ℤ) : Fits s (s.r k) (.home k) := by
  rw [L_rate s k]
  exact rung ..

theorem viaN {s t : Rate} {k : ℕ} {a} (h : Fits s (t.r k) a) : Fits s (t.n k) a := by
  rwa [Rate.cast_n]
end Fits

end OAI.NumberTheory.Beal.Rate.Ladder
end
end

section
/-
Compare Lean.Expr.
The truth helper parallels reflBoolTrue. See also truePf in Numerics.

Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Estimates in terms of a rate

For explicit quantitative estimates in the entropy calibration and synthesis.
`g.rates rfl` compares two real expressions or proves a strict natural inequality at the rate `g`;
`rfl` is the computed comparison of the bounds.
Similar goal to the nat slack bound `diag_bound` in
Transcendence.Tensor.Diagonal.Bound. We enclose real expressions in intervals
with endpoints on a geometric scale (`OAI.NumberTheory.Beal.Rate.Ladder`).
Instance search for `Est s x a` propagates these bounds through expressions with the `Fits`
lemmas, and the kernel evaluates the resulting boxes. They round outwards to powers of the rate at
resolution 10⁻⁶.

Bounds from hypotheses are given before, as local instances. With `h : x ≤ y` (or `<`, also in `ℕ`)
`haveI := g.upper h` bounds `x` from above and `haveI := g.lower h` bounds `y` from below;
`g.value h` is for `h : x = y` and `g.absval h` for `h : |x| ≤ y`. Each of them can use the
ones before.

For exponentials use the one-sided estimates `Rate.r_le_exp` and `Rate.exp_le_r` below.
-/

set_option autoImplicit false
@[expose] public section
namespace OAI.NumberTheory.Beal.Rate
namespace Ladder
/-- The box `a` encloses `x`. -/
class Est (s : Rate) (x : ℝ) (a : outParam Box) : Prop where
  fits : Fits s x a

section
variable {s : Rate} {x y : ℝ} {a b : Box}
instance (priority := 10) : Est s x .any := ⟨.any s x⟩
instance (priority := 20) {n : ℕ} : Est s n .nn := ⟨.natNN s n⟩
instance : Est s 0 .zero := ⟨.zero s⟩
instance : Est s 1 .one := ⟨.one s⟩
instance : Est s (0 : ℕ) .zero := ⟨.lit s 0⟩
instance : Est s (1 : ℕ) .one := ⟨.lit s 1⟩
instance {n : ℕ} [n.AtLeastTwo] : Est s ofNat(n) (.lit n) := ⟨.lit s n⟩
instance {n : ℕ} [n.AtLeastTwo] : Est s (ofNat(n) : ℕ) (.lit n) := ⟨.lit s n⟩
instance {k : ℤ} : Est s (s.r k) (.home k) := ⟨.home s k⟩
instance {k : ℕ} : Est s (s.n k) (.home k) := ⟨.viaN (.home s k)⟩
instance [hx : Est s x a] : Est s (-x) a.neg := ⟨hx.fits.neg⟩
instance [hx : Est s x a] [hy : Est s y b] : Est s (x + y) (a.add b) := ⟨hx.fits.add hy.fits⟩
instance [hx : Est s x a] [hy : Est s y b] : Est s (x - y) (a.sub b) := ⟨hx.fits.sub hy.fits⟩
instance [hx : Est s x a] [hy : Est s y b] : Est s (x * y) (a.mul b) := ⟨hx.fits.mul hy.fits⟩
instance [hx : Est s x a] [hy : Est s y b] : Est s (x / y) (a.div b) := ⟨hx.fits.div hy.fits⟩
instance [hx : Est s x a] [hy : Est s y b] : Est s (max x y) (a.max b) := ⟨hx.fits.max hy.fits⟩
instance [hx : Est s x a] : Est s |x| a.abs := ⟨hx.fits.abs⟩
instance [hx : Est s x a] : Est s (x ^ 2) a.sq := ⟨hx.fits.sq⟩
end

/-- The proposition `p` is `x ≤ y` or, if `strict`, `x < y`, maybe for natural numbers. -/
class Ineq (p : Prop) (strict : outParam Bool) (x y : outParam ℝ) : Prop where
  iff : p ↔ cond strict (x < y) (x ≤ y)
instance {x y : ℝ} : Ineq (x ≤ y) false x y := ⟨Iff.rfl⟩
instance {x y : ℝ} : Ineq (x < y) true x y := ⟨Iff.rfl⟩
instance {m n : ℕ} : Ineq (m ≤ n) false m n := ⟨Nat.cast_le.symm⟩
instance {m n : ℕ} : Ineq (m < n) true m n := ⟨Nat.cast_lt.symm⟩

theorem Ineq.le {p : Prop} {strict x y} [hp : Ineq p strict x y] (h : p) : x ≤ y := by
  have h := hp.iff.mp h
  cases strict
  · exact h
  · exact h.le

def Box.compare (strict : Bool) (a b : Box) : Bool := cond strict (a.lt b) (a.le b)
end Ladder

open Ladder
section
variable (s : Rate) {p : Prop} {strict : Bool} {x y : ℝ} {a b : Box}
/-- Use `h : x ≤ y` to bound `x` from above. -/
theorem upper (h : p) [Ineq p strict x y] [hy : Est s y b] [hx : Est s x a] :
    Est s x (a.inter b.below) := ⟨hx.fits.inter (hy.fits.below (Ineq.le h))⟩

/-- Use `h : x ≤ y` to bound `y` from below. -/
theorem lower (h : p) [Ineq p strict x y] [hx : Est s x a] [hy : Est s y b] :
    Est s y (b.inter a.above) := ⟨hy.fits.inter (hx.fits.above (Ineq.le h))⟩

/-- Use `h : x = y` to bound `x`. -/
theorem value (h : x = y) [hy : Est s y b] : Est s x b := h ▸ hy

/-- Use `h : |x| ≤ y` to bound `x` on both sides. -/
theorem absval (h : |x| ≤ y) [hy : Est s y b] : Est s x ⟨b.u, b.u⟩ :=
  ⟨(hy.fits.below h).abs_back⟩

/-- Compare two real expressions or prove an inequality of natural numbers at the rate `s`. -/
theorem rates [hp : Ineq p strict x y] [hx : Est s x a] [hy : Est s y b]
    (h : Box.compare strict a b = true) : p := by
  refine hp.iff.mpr ?_
  cases strict
  · exact hx.fits.le hy.fits h
  · exact hx.fits.lt hy.fits h
end
end OAI.NumberTheory.Beal.Rate
end

namespace OAI.NumberTheory.Beal.Rate
open Real
/-- Outside the polynomial scale a single coarse estimate suffices. -/
public theorem r_le_exp (g : Rate) {x : ℝ} (hx : g.r 2 ≤ x) : g.r 10000000000 ≤ exp x := by
  rw [← log_le_log_iff (g.r_pos _) (exp_pos _), log_exp, g.log_r]
  norm_num
  haveI := g.upper (log_le_sub_one_of_pos (g.r_pos 1))
  haveI := g.lower hx
  exact g.rates rfl

public theorem exp_le_r (g : Rate) {x : ℝ} (hx : x ≤ -g.r 2) : exp x ≤ g.r (-10000000000) := by
  rw [g.r_neg, ← inv_inv (exp x), ← exp_neg]
  exact inv_anti₀ (g.r_pos _) (g.r_le_exp (le_neg.mpr hx))
end OAI.NumberTheory.Beal.Rate

end
