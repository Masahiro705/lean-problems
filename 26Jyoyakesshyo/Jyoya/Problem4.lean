import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # 4. A functional equation on the positive half-line -/

namespace Jyoya.Problem4

/-- Only the restriction of `f` to the open positive half-line is used. -/
def Equation (f : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 < x → 0 < y →
    f (f x + y / x) + f (f x + 1 / (x * y)) = f (f (x * y)) / y

private lemma scale (f : ℝ → ℝ) (he : Equation f) (t : ℝ) (ht : 0 < t) :
    f (f t) = f (f 1) * t := by
  let u := Real.sqrt t
  have hu : 0 < u := Real.sqrt_pos.mpr ht
  have hu2 : u * u = t := Real.mul_self_sqrt ht.le
  have h := he u u hu hu
  have h' := he u (1/u) hu (by positivity)
  rw [hu2] at h
  rw [show u * (1/u) = 1 by field_simp, show 1 / u / u = 1 / (u*u) by ring,
    show 1 / 1 = u/u by field_simp, one_div u, div_inv_eq_mul] at h'
  rw [← hu2] at h ⊢
  rw [← mul_assoc]
  apply (div_eq_iff hu.ne').mp
  rw [← h, add_comm, h']

/-- Two antitone positive functions with arbitrarily small values cannot differ
by a nonzero term invariant under doubling. -/
theorem solution_real (f : ℝ → ℝ) (hf : ∀ x, 0 < x → 0 < f x) :
    Equation f ↔ ∀ x, 0 < x → f x = 1 / x := by
  constructor
  · intro he
    have hc := hf _ (hf 1 one_pos)
    have onto (a : ℝ) (ha : 0 < a) : ∃ x, 0 < x ∧ f x = a := by
      have h : 0 < a / f (f 1) := by positivity
      exact ⟨_, hf _ h, (scale f he _ h).trans (by field_simp)⟩
    have inj (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : f a = f b) : a = b := by
      apply mul_left_cancel₀ hc.ne'
      rw [← scale f he _ ha, ← scale f he _ hb, h]
    have dec {a b : ℝ} (ha : 0 < a) (hab : a < b) : f b < f a := by
      obtain ⟨x,hx,rfl⟩ := onto a ha
      have hy : 0 < (b - f x) * x := mul_pos (sub_pos.mpr hab) hx
      have h := he x _ hx hy
      rw [mul_div_cancel_right₀ _ hx.ne', add_sub_cancel, scale f he _ (mul_pos hx hy),
        ← mul_assoc (f (f 1)) x, mul_div_cancel_right₀ _ hy.ne', ← scale f he _ hx] at h
      exact lt_of_lt_of_eq (lt_add_of_pos_right _ (hf _ (by have := hf x hx; positivity))) h
    have diff (x : ℝ) (hx : 0 < x) : f (2*x) - 1/(2*x) = f x - 1/x := by
      have h := he (2*x) 1 (by positivity) one_pos
      rw [mul_one, div_one, scale f he _ (by positivity)] at h
      have hd : f (2*x) + 1/(2*x) = f x := by
        apply inj _ _ (by have := hf (2*x) (by positivity); positivity) (hf x hx)
        rw [scale f he _ hx]
        linarith
      rw [← hd]
      ring
    intro x hx
    have orbit (n : ℕ) : f (2^n*x) - 1/(2^n*x) = f x - 1/x := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_assoc, diff _ (by positivity), ih]
    apply sub_eq_zero.mp
    by_contra hne
    let ε := |f x - 1/x|
    have hε : 0 < ε := abs_pos.mpr hne
    obtain ⟨a,ha,hfa⟩ := onto ε hε
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max a (1/ε) / x) (by norm_num : (1:ℝ) < 2)
    obtain ⟨hna,hnb⟩ := max_lt_iff.mp ((div_lt_iff₀ hx).mp hn)
    have h1 := (dec ha hna).trans_eq hfa
    have hp : 0 < (2:ℝ)^n*x := by positivity
    have h2 : 1/(2^n*x) < ε := (div_lt_iff₀ hp).mpr (by
      rw [mul_comm]; exact (div_lt_iff₀ hε).mp hnb)
    apply lt_irrefl ε
    change |f x - 1/x| < ε
    rw [← orbit n, abs_lt]
    constructor <;> linarith [hf _ hp, show 0 < 1/(2^n*x) by positivity]
  · intro hr x y hx hy
    have := hf x hx
    rw [hr _ (by positivity), hr (f x + 1 / (x*y)) (by positivity), hr _ (hf _ (mul_pos hx hy)),
      hr _ (mul_pos hx hy), hr _ hx]
    field_simp
    ring

/-- The domain and codomain consist literally of the strictly positive reals. -/
abbrev PosReal := {x : ℝ // 0 < x}

private theorem val_div (x y : PosReal) : (x / y).val = x.val / y.val := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  rfl

/-- Both directions, with all operations internal to the positive half-line. -/
theorem solution (f : PosReal → PosReal) :
    (∀ x y, f (f x + y / x) + f (f x + 1 / (x * y)) = f (f (x * y)) / y) ↔
    ∀ x, f x = 1 / x := by
  let g : ℝ → ℝ := fun x => if h : 0 < x then (f ⟨x, h⟩).val else 1
  have hg (x : PosReal) : g x.val = (f x).val := dif_pos x.property
  have pos (x : ℝ) (hx : 0 < x) : 0 < g x := by
    rw [show g x = (f ⟨x, hx⟩).val from hg ⟨x, hx⟩]
    exact (f _).property
  have bridge (x y : PosReal) :
      f (f x + y / x) + f (f x + 1 / (x * y)) = f (f (x * y)) / y ↔
      g (g x.val + y.val / x.val) + g (g x.val + 1 / (x.val * y.val)) =
        g (g (x.val * y.val)) / y.val := by
    rw [← Subtype.val_inj, Positive.coe_add, val_div, ← hg, ← hg, ← hg,
      Positive.coe_add, Positive.coe_add, val_div, val_div, ← hg, ← hg]
    rfl
  have heq : (∀ x y, f (f x + y / x) + f (f x + 1 / (x * y)) = f (f (x * y)) / y) ↔
      Equation g :=
    ⟨fun h x y hx hy => (bridge ⟨x,hx⟩ ⟨y,hy⟩).mp (h _ _),
      fun h x y => (bridge x y).mpr (h _ _ x.property y.property)⟩
  rw [heq, solution_real g pos]
  constructor
  · intro h x
    apply Subtype.ext
    rw [val_div, ← hg, h _ x.property]
    rfl
  · intro h x hx
    have h' := congrArg Subtype.val (h ⟨x,hx⟩)
    rw [val_div, ← hg] at h'
    exact h'

end Jyoya.Problem4
