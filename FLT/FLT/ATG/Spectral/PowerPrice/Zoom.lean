-- Consolidated from FLTspeedrun proof-lines for lean-problems/FLT (Apache-2.0). See NOTICE.
module
public import FLT.ATG.Spectral.PowerPrice.PowerSensors
public import FLT.ATG.Foundation.WeakComposition
import Mathlib.Tactic.LinearCombination
public import FLT.ATG.Spectral.Degree.PowerBody
import FLT.ATG.Arithmetic.Place.Value
public import FLT.ATG.Spectral.Gauss.Mirror
public import FLT.ATG.Spectral.Asymptotic

section
-- Revised for ShortFLT9, adapted from OpenAI.
@[expose] public noncomputable section
namespace OAI.NumberTheory.Beal.PowerPrice
open Cone Gauss OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S : Type} {ι : S → Type} {A X B : Type} [Field A] [Field B]
abbrev Var (X : Type) (ι : S → Type) := Sigma ι ⊕ S × Fin (Nat.card X)

/-- Extract signal variables. -/
def sig {C : Type} (z : Var X ι → C) (s : S) (i : ι s) := z (.inl ⟨s, i⟩)

/-- Marker variable, replaced by 1 at index zero. -/
def mark {C : Type} [One C] (z : Var X ι → C) (s : S) (k : Fin (Nat.card X)) : C :=
  if k.val = 0 then 1 else z (.inr ⟨s, k⟩)

/-- Combine the two sets of weights. -/
def extend (X : Type) (w : ∀ s, ι s → ℝ) (f : S → ℕ → ℝ) : Var X ι → ℝ :=
  Sum.elim (fun p => w p.1 p.2) (fun p => f p.1 p.2.val)
lemma smul_extend (w : ∀ s, ι s → ℝ) (g : ℝ) : g • extend X w 0 = extend X (g • w) 0 := by
  ext (p|p)
  · rfl
  · simp [extend]

variable [Fintype S] [∀ s, Fintype (ι s)]
def vars (X : Type) (a : Arena A B) (w : ∀ s, ι s → ℝ) := sig (a.x (extend X w 0))
lemma av_vars {a : Arena A B} {p : PriceAt B} (ha : a.Generic p)
    (w : ∀ s, ι s → ℝ) (s : S) (i : ι s) : p.av (vars X a w s i) = Real.exp (-w s i) := ha _ _

namespace Rig
variable (R : Rig A X ι) [Finite X] [Nonempty X]
def trial : Trial A (Var X ι) X where
  env := R.env
  tap := R.tap
  S := S
  idx _ := Fin (Nat.card X)
  site s := up (R.top s)
  coeff s k x := mark MvPolynomial.X s k *
    R.signal MvPolynomial.C (sig MvPolynomial.X) s x ^ k.val
  sep := R.separates
  unit _ := ⟨⟨0, Nat.card_pos⟩, fun x => by simp [mark]⟩
  integral s k x := by
    apply mul_mem
    · unfold mark
      split
      · exact one_mem _
      · exact intPoly_X _
    · apply pow_mem
      exact sum_mem fun i _ =>
        mul_mem (intPoly_X _) (intPoly_C (R.integral s i x))

lemma trial_dim : R.trial.dim = (1 + Fintype.card S) * Real.log (Nat.card X) := by
  change Real.log _ + (∑ _s : S, Real.log (Nat.card (Fin (Nat.card X)))) = _
  simp [add_mul]

lemma trial_scale (g : ℝ) : (R.scale g).trial = R.trial.scale g := by
  simp only [Trial.scale, trial, scale, up_mul]
  rfl

lemma trial_eval (σ : A →+* B) (z : Var X ι → B) (s : S) (k : Fin (Nat.card X)) (x : X) :
    MvPolynomial.eval₂Hom σ z (R.trial.coeff s k x) =
      mark z s k * R.signal σ (sig z) s x ^ k.val := by
  dsimp only [trial]
  rw [map_mul, map_pow]
  congr 1
  · unfold mark
    split <;> simp
  simp [signal, sig]

omit [Finite X] [Nonempty X] in
lemma av_mark {a : Arena A B} {p : PriceAt B} (ha : a.Generic p)
    (w : ∀ s, ι s → ℝ) (f : S → ℕ → ℝ) (s : S) (hf : f s 0 = 0) (k : Fin (Nat.card X)) :
    p.av (mark (a.x (extend X w f)) s k) = Real.exp (-f s k.val) := by
  unfold mark
  split
  · rename_i h
    rw [map_one, h, hf, neg_zero, Real.exp_zero]
  exact ha _ _
end Rig
end OAI.NumberTheory.Beal.PowerPrice
end
end

section
-- Revised for ShortFLT9, adapted from OpenAI.
@[expose] public noncomputable section
open Real Finset
open scoped BigOperators
namespace OAI.NumberTheory.Beal.PowerPrice
open OAI.Combinatorics
def pen (r b : ℝ) (k : ℕ) : ℝ := k * (max 0 (log k - log (b*r) - 1)) / (2*b)
@[simp] lemma pen_zero (r b : ℝ) : pen r b 0 = 0 := by simp [pen]
lemma pen_mono (r : ℝ) {b : ℝ} (hb : 0 < b) : Monotone (pen r b) := by
  intro k l h
  unfold pen
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases hk : k = 0
  · rw [hk, Nat.cast_zero, zero_mul]; positivity
  have hk' : 0 < k := k.pos_of_ne_zero hk
  gcongr

private lemma tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : x * (log y - log x + 1) ≤ y := by
  rcases hx.eq_or_lt with h | h
  · simpa [← h, zero_mul] using hy.le
  rw [← log_div hy.ne' h.ne', mul_comm, ← le_div_iff₀ h, ← le_sub_iff_add_le]
  exact log_le_sub_one_of_pos (by positivity)

lemma pow_le {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (k : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    exp (-b * pen r b k) * z^k ≤ exp (b*r/2 * z^2) := by
  by_cases hk : k = 0
  · simpa [hk, pen_zero, mul_zero, exp_zero, pow_zero, mul_one] using one_le_exp (by positivity)
  rcases hz.eq_or_lt with h | h
  · simp [← h, zero_pow hk, mul_zero]
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp, log_pow, log_exp]
  have t := tangent (Nat.cast_nonneg (α := ℝ) k) (show 0 < b*r*z^2 by positivity)
  rw [log_mul (by positivity) (by positivity), log_pow] at t
  push_cast at t
  have l : (k : ℝ) * (log k - log (b*r) - 1) ≤ pen r b k * (2*b) := by
    rw [pen, div_mul_cancel₀ _ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)
  linear_combination t / 2 + l / 2

/-- Expectation envelope. -/
def G (r : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 / 2 * (log (p.2 + p.1) - log r - eulerMascheroniConstant) + r / 2
lemma G_continuousAt (r : ℝ) {m : ℝ} (hm : 0 < m) : ContinuousAt (G r) (0,m) := by
  unfold G
  fun_prop (disch := simp; positivity)

lemma G_limit {m : ℝ} (hm : 0 < m) (α : ℝ) :
    G (m * exp (-2*α)) (0,m) =
      m * (α - eulerMascheroniConstant/2 + exp (-2*α)/2) := by
  simp only [G, add_zero]
  rw [log_mul hm.ne' (by positivity), log_exp]
  ring

private lemma pen_le {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (k : ℕ) :
    pen r b k ≤ ((k : ℝ) * log k - k * (log (b*r) + 1) + b*r) / (2*b) := by
  rw [pen]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_max_of_nonneg _ _ (by positivity)]
  apply max_le
  · linear_combination tangent (Nat.cast_nonneg (α := ℝ) k) (show 0 < b*r by positivity)
  · linear_combination mul_nonneg hb.le hr.le

lemma expect_pen_le {r b : ℝ} (hr : 0 < r) (hb : 0 < b) {n : ℕ} (d : ℕ) (i : Fin n) :
    𝔼 k : WeakComposition n d, pen r b (k.val i) ≤ G r (1/b, d/n/b) := by
  have : NeZero n := ⟨i.pos.ne'⟩
  refine (expect_le_expect fun k _ => pen_le hr hb (k.val i)).trans ?_
  rw [← expect_div, expect_add_distrib, expect_sub_distrib, Fintype.expect_const,
    ← expect_mul _ _ (log (b*r)+1), WeakComposition.expect_val]
  simp only [G]
  rw [← add_div, log_div (by positivity) hb.ne', log_mul hb.ne' hr.ne']
  linear_combination WeakComposition.expect_mul_log_le d i / (2*b) + r/2 * mul_inv_cancel₀ hb.ne'
end OAI.NumberTheory.Beal.PowerPrice
end
end

section
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
namespace OAI.NumberTheory.Beal.PowerPrice
open Real Finset
open scoped BigOperators RealInnerProductSpace
private lemma sign_energy {ν ι : Type} [Fintype ι] [Fintype (ν → Bool)]
    (v : ι → ν) (hv : Function.Injective v) (z : ι → ℂ) :
    (𝔼 d : ν → Bool, ‖∑ i, if d (v i) then -z i else z i‖ ^ 2) = ∑ i, ‖z i‖ ^ 2 := by
  classical
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · rw [← Fintype.expect_const (ι := ν → Bool) ⟪z i, z i⟫]
    refine expect_congr rfl fun d _ => ?_
    split
    · rw [inner_neg_left, inner_neg_right, neg_neg]
    · rfl
  · intro j _ h
    rw [← neg_eq_self, ← expect_neg_distrib]
    let e : (ν → Bool) ≃ (ν → Bool) := Equiv.piCongrRight fun a =>
      if v i = a then ⟨not, not, Bool.not_not, Bool.not_not⟩ else Equiv.refl _
    apply Fintype.expect_equiv e
    intro d
    rw [← inner_neg_left]
    congr 1
    · cases hd : d (v i) <;> simp [e, hd]
    · simp [e, hv.ne h.symm]
  · simp

open Gauss
variable {K A X S : Type} {ι : S → Type} [Field K] [Field A]
@[expose] public def Rig.RMS [∀ s, Fintype (ι s)] [NumberField K] [Fintype X]
    (R : Rig A X ι) (e : K →+* A) (ρ : (K →+* ℂ) → ∀ s, ι s → ℝ) : Prop :=
  ∃ B : (K →+* ℂ) → S → ℝ,
    (∀ (σ : A →+* ℂ) s, ∑ i, exp (2 * ρ (σ.comp e) s i) *
      (𝔼 x, ‖σ (R.coeff s i x)‖ ^ 2) ≤ B (σ.comp e) s) ∧
    (∀ s, 𝔼 σ, B σ s ≤ 1)

/-- Weights of the marker variables in the initial trial. -/
@[expose] public def charges (m : S → ℝ) (α b ε : ℝ) (s : S) (k : ℕ) :=
  ε * pen (m s * exp (-2*α)) b k

@[simp] public lemma charges_zero (m : S → ℝ) (α b ε : ℝ) (s : S) :
    charges m α b ε s 0 = 0 := by simp [charges]
private def signed (z : Var X ι → ℂ) (d : Var X ι → Bool) (j : Var X ι) :=
  if d j then -z j else z j
private def radius (ρ : ∀ s, ι s → ℝ) (m : S → ℝ) (α b : ℝ) : Var X ι → ℝ :=
  extend X (fun s i => α + ρ s i) (charges m α b (-b))

variable [∀ s, Fintype (ι s)] (R : Rig A X ι)
section Single
variable (σ : A →+* ℂ) {ρ : ∀ s, ι s → ℝ} {m : S → ℝ} {α b : ℝ}
  {z : Var X ι → ℂ} (hz : ∀ j, ‖z j‖ = exp (radius ρ m α b j))
include hz
private lemma entry [Fintype S] [Finite X] [Nonempty X] (d : Var X ι → Bool) (x : X)
    (s : S) (k : Fin (Nat.card X)) (hb : 0 < b) (hm : 0 < m s) :
    ‖MvPolynomial.eval₂Hom σ (signed z d) (R.trial.coeff s k x)‖ ≤
      exp (b * (m s * exp (-2*α)) / 2 * ‖R.signal σ (sig (signed z d)) s x‖ ^ 2) := by
  have h : ‖mark (signed z d) s k‖ = exp (-b * pen (m s * exp (-2*α)) b k.val) := by
    unfold mark
    split
    · rename_i h
      rw [norm_one, h, pen_zero, mul_zero, exp_zero]
    unfold signed
    split
    · rw [norm_neg]; exact hz _
    · exact hz _
  rw [R.trial_eval, norm_mul, norm_pow, h]
  exact pow_le (by positivity) hb _ (norm_nonneg _)

variable [Fintype (Var X ι → Bool)]
private lemma energy (x : X) (s : S) :
    (𝔼 d, ‖R.signal σ (sig (signed z d)) s x‖ ^ 2) =
      exp (2 * α) * ∑ i, exp (2 * ρ s i) * ‖σ (R.coeff s i x)‖ ^ 2 := by
  simp only [Rig.signal, sig, signed, ite_mul, neg_mul]
  rw [sign_energy, mul_sum]
  · refine sum_congr rfl fun i _ => ?_
    rw [norm_mul, mul_pow, hz, show radius (X:=X) ρ m α b _ = α + ρ s i from rfl]
    simp only [sq, two_mul, exp_add]; ac_rfl
  · intro i j h
    simpa using h

private lemma average [Fintype X] (s : S) {B : ℝ} (hb : 0 < b) (hm : 0 < m s)
    (h : ∑ i, exp (2 * ρ s i) * (𝔼 x, ‖σ (R.coeff s i x)‖ ^ 2) ≤ B) :
    (𝔼 d, 𝔼 x, b * (m s * exp (-2*α)) / 2 * ‖R.signal σ (sig (signed z d)) s x‖ ^ 2)
      ≤ b * (m s / 2 * B) := by
  rw [expect_comm]
  simp_rw [← mul_expect, energy R σ hz, ← mul_expect, expect_sum_comm, ← mul_expect]
  rw [neg_mul, exp_neg]
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by positivity)) hb.le)
  field_simp
end Single

/-- Weights in the initial rig. -/
@[expose] public def wt (Q : ∀ s, ι s → ℝ) (b : ℝ) (s : S) (i : ι s) := Q s i / b
/-- How the weight numerators shift with the torus radii. -/
@[expose] public def shift (Q : ∀ s, ι s → ℝ) (κ α : ℝ) (ρ : ∀ s, ι s → ℝ) (s : S) (i : ι s) :=
  Q s i + κ * (α + ρ s i)

/-- Construct admissible torus bounds for the cancellation product formula step. -/
public lemma arch_exists [NumberField K] [Fintype S] [Fintype X] [Nonempty X]
    [Fintype (Var X ι → Bool)]
    {e : K →+* A} (Q : ∀ s, ι s → ℝ) (α : ℝ) {ρ : (K →+* ℂ) → ∀ s, ι s → ℝ}
    (hR : R.RMS e ρ) {m : S → ℝ} (hm : ∀ s, 0 < m s)
    {κ b q : ℝ} (hk : 0 < κ) (hb : 0 < b) (hq : 0 ≤ q) :
    ∃ M : (K →+* ℂ) → ℝ, (𝔼 σ, M σ ≤ b * ∑ s, m s / 2) ∧
      R.trial.Arch e (fun σ j =>
        let w := extend X (wt Q b) (charges m α b (κ/(1+q))) j
        (extend X (wt (shift Q κ α (ρ σ)) b) 0 j - w +
          q * (extend X (wt Q b) 0 j - w)) / (κ/b)) M id := by
  obtain ⟨B,hB,hmean⟩ := hR
  refine ⟨fun σ => ∑ s, b * (m s / 2 * B σ s), ?_, ?_⟩
  · rw [expect_sum_comm, mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [← mul_expect, ← mul_expect]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
      (div_nonneg (hm s).le (by norm_num)) (hmean s)) hb.le
  intro σ z hz'
  have hz (j) : ‖z j‖ = exp (radius (ρ (σ.comp e)) m α b j) := by
    rw [hz']
    congr 1
    cases j <;>
      simp only [radius, extend, wt, shift, charges, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, sub_self, mul_zero, add_zero] <;>
      field_simp <;> ring
  refine ⟨fun d x => ∑ s, b * (m s * exp (-2*α)) / 2 *
    ‖R.signal σ (sig (signed z d)) s x‖ ^ 2, ?_, ?_⟩
  · intro d x k
    rw [exp_sum]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun s _ => entry R σ hz d x s (k s) hb (hm s))
  · simpa only [expect_sum_comm] using sum_le_sum fun s _ => average R σ hz s hb (hm s) (hB σ s)
end OAI.NumberTheory.Beal.PowerPrice
end
end

section
-- Revised for ShortFLT9, adapted from OpenAI.
@[expose] public noncomputable section
namespace OAI.NumberTheory.Beal.PowerPrice.Rig
open Cone
variable {A X S B : Type} [Field A] [Field B] {ι : S → Type}
variable (R : Rig A X ι)
lemma absorb_tap [Finite X] (L : PriceModel) :
    Body.view L R.tap + Body.tap L 0 id = Body.view L R.tap := by
  rw [Body.tap, ← Body.view_sup, sup_eq_left.mpr R.tap_zero.copy_le]

variable [∀ s, Fintype (ι s)]
lemma av_signal_lt (p : PriceAt B) (e : A →+* B) (z : ∀ s, ι s → B) (s : S)
    {c : ℝ} (hc : 0 < c) (hz : ∀ i, p.av (z s i) < c) (x : X) : p.av (R.signal e z s x) < c := by
  refine Finset.sum_induction _ (fun y => p.av y < c)
    (fun _ _ h k => (p.ultra ..).trans_lt (max_lt h k)) (by rwa [map_zero]) ?_
  intro i _
  rw [map_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_right (p.av.nonneg _) ?_) (hz i)
  exact OAI.NumberTheory.Transcendence.Arith.abv_le_one_of_isIntegral p.ultra
    ((R.integral s i x).map e.toIntAlgHom)

variable [Finite X]
def leg (p : PriceAt B) (e : A →+* B) (z : ∀ s, ι s → B) (s : S) (f : ℕ → ℝ) : Leg p.lab X :=
  Leg.series p.lab (R.signal e z s) f

variable [Fintype S]
variable (p : PriceAt B) (e : A →+* B) (z : ∀ s, ι s → B) (f : S → ℕ → ℝ)
def body : Body p.lab X := Body.view p.lab R.tap + ∑ s, (R.leg p e z s (f s)).atSite (up (R.top s))
lemma sep_body : (R.body p e z f).Sep := (Body.sep_view R.separates).add_right _
def charge : ℝ := (R.body p e z f).cost R.env

/-- The price without penalties. -/
def cost : ℝ := R.charge p e z 0
lemma cost_eq_power (h : ∀ s x, p.av (R.signal e z s x) ≤ 1) :
    R.cost p e z =
      (Body.view p.lab R.tap +
        ∑ s, (Leg.power p.lab (R.signal e z s)).atSite (up (R.top s))).cost R.env := by
  simp only [cost, charge, body, leg, Pi.zero_apply, Leg.series_zero_pen (L := p.lab) (h _)]
end OAI.NumberTheory.Beal.PowerPrice.Rig

namespace OAI.NumberTheory.Beal.PowerPrice
section
open Gauss Cone OAI.NumberTheory.Transcendence.Arith Finset
open scoped BigOperators
variable {K A X S B : Type} {ι : S → Type} [Field A] [Field B]
lemma charges_mono (m : S → ℝ) (α : ℝ) {b ε : ℝ} (hb : 0 < b) (hε : 0 ≤ ε) (s : S) :
    Monotone (charges m α b ε s) := fun _ _ h => mul_le_mul_of_nonneg_left (pen_mono _ hb h) hε

namespace Rig
variable [Fintype S] [∀ s, Fintype (ι s)] (R : Rig A X ι)
section Finite
variable [Finite X] [Nonempty X]
variable {a : Arena A B} {p : PriceAt B} (ha : a.Generic p)
variable (w : ∀ s, ι s → ℝ)
def bid (a : Arena A B) (p : PriceAt B) (w : ∀ s, ι s → ℝ) : ℝ := R.trial.price a p (extend X w 0)

include ha
lemma leg_eq {f : S → ℕ → ℝ} (s : S) (hf : f s 0 = 0) :
    R.trial.leg a p (extend X w f) s = R.leg p a.emb (vars X a w) s (f s) := by
  apply (R.trial.gen_leg ..).unique
  erw [show (fun k x => a.eval _ _) =
       (fun k : Fin (Nat.card X) => mark (a.x (extend X w f)) s k •
          R.signal a.emb (vars X a w) s ^ k.val)
      from funext fun k => funext fun x => R.trial_eval _ (a.x (extend X w f)) s k x]
  exact (Leg.gen_series_card _ _ hf).rescale fun k =>
    (av_mark ha w f s hf k).trans (p.lab.av_scl _).symm

lemma price_eq {f : S → ℕ → ℝ} (hf : ∀ s, f s 0 = 0) :
    R.trial.price a p (extend X w f) = R.charge p a.emb (vars X a w) f := by
  unfold Trial.price charge
  change Body.cost _ R.env = Body.cost _ R.env
  congr 1
  unfold Trial.body body
  change Body.view p.lab R.tap + (∑ s : S, _) = _
  congr 1
  exact sum_congr rfl fun s _ => congrArg (Leg.atSite · _) (R.leg_eq ha w s (hf s))

lemma bid_eq : R.bid a p w = R.cost p a.emb (vars X a w) := R.price_eq ha w (fun _ => rfl)
lemma price_le [Costs] {f : S → ℕ → ℝ} (hf : ∀ s, f s 0 = 0) (hm : ∀ s, Monotone (f s)) :
    R.trial.price a p (extend X w f) ≤ R.bid a p w := by
  rw [R.bid_eq ha, R.price_eq ha w hf]
  refine Costs.cost_mono R.env (R.sep_body ..) (R.sep_body ..)
    (add_le_add le_rfl (sum_le_sum fun s _ => Leg.atSite_mono ?_ _))
  refine (Leg.gen_series_card p.lab _ (hf s)).le fun k => ?_
  exact p.lab.shrink_scl ((hf s).ge.trans (hm s (Nat.zero_le _)))
    ((Leg.gen_series_card _ _ (pen := 0) rfl).mem k)
end Finite

variable [Field K] [NumberField K] {e : K →+* A} {P : System e}
section Finite
variable [Finite X] [Nonempty X]
def cold (P : System e) (w : ∀ s, ι s → ℝ) := R.bid P.arena P.cold w
lemma cold_scale (h : P.Valid) (w : ∀ s, ι s → ℝ) {g : ℝ} (hg : 0 < g) :
    (R.scale g).cold P (g • w) = g * R.cold P w := by
  rw [cold, bid, trial_scale, ← smul_extend]
  exact h.hom _ _ hg

def drop (P : System e) (w : ∀ s, ι s → ℝ) (f : S → ℕ → ℝ) :=
  R.cold P w - P.coldPrice R.trial (extend X w f)

/-- Left side with possible penalties. -/
def debit (P : System e) (V : Finset (FinPlace K)) (t : ℝ) (w : ∀ s, ι s → ℝ) (f : S → ℕ → ℝ) :=
  ∑ v ∈ V, v.place.weight * P.mean v t (P.loss R.trial (extend X w f))
lemma debit_transfer [Costs] (h : P.Valid) (V : Finset (FinPlace K))
    {t : ℝ} (ht : 0 < t) (w : ∀ s, ι s → ℝ)
    {f : S → ℕ → ℝ} (hf : ∀ s, f s 0 = 0) (hm : ∀ s, Monotone (f s)) :
    R.debit P V t w 0 ≤
      R.debit P V t w f + (∑ v ∈ V, v.place.weight) * R.drop P w f := by
  rw [debit, debit, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
  rw [add_comm, ← sub_le_iff_le_add, ← map_sub]
  refine (P.mean v t).le_const ((h.bdd _ _ _ ht).sub (h.bdd _ _ _ ht)) fun s => ?_
  rw [Pi.sub_apply, System.loss, System.loss, sub_sub_sub_comm]
  exact sub_le_self _ (sub_nonneg.mpr (R.price_le (P.generic_lab s) w hf hm))
end Finite

private lemma estimate {ι' : Type} [Fintype ι'] [Nonempty ι']
    {b κ q d c p a z z' W : ℝ} {M c' : ι' → ℝ} (hb : 0 < b) (hk : 0 < κ) (hM : 𝔼 i, M i ≤ b * a)
    (ht : z ≤ z' + W * (c-p)) (hpf : z' ≤ 𝔼 i, (κ/b * (M i + d) + (c' i - p) + q * (c-p))) :
    z ≤ (𝔼 i, (c' i - c)) + κ/b * d + κ*a + (1+q+W) * (c-p) := by
  rw [expect_add_distrib, Fintype.expect_const, expect_add_distrib, ← mul_expect,
    expect_add_distrib, Fintype.expect_const, expect_sub_distrib, Fintype.expect_const] at hpf
  rw [expect_sub_distrib, Fintype.expect_const]
  have ub : κ/b * (𝔼 i, M i) ≤ κ*a :=
    (mul_le_mul_of_nonneg_left hM (div_nonneg hk.le hb.le)).trans_eq (by field_simp)
  linear_combination ht + hpf + ub

lemma empirical [Costs] [Fintype X] [Nonempty X] (h : P.Valid)
    (V : Finset (FinPlace K)) (Q : ∀ s, ι s → ℝ) (α : ℝ)
    {ρ : (K →+* ℂ) → ∀ s, ι s → ℝ} (hR : R.RMS e ρ)
    {m : S → ℝ} (hm : ∀ s, 0 < m s) {κ b q : ℝ} (hk : 0 < κ) (hb : 0 < b) (hq : 0 ≤ q) :
    R.debit P V (κ/b) (wt Q b) 0 ≤
      (𝔼 σ, (R.cold P (wt (shift Q κ α (ρ σ)) b) - R.cold P (wt Q b)))
      + κ/b * R.trial.dim + κ * (∑ s, m s / 2)
      + (1 + q + ∑ v ∈ V, v.place.weight) *
        R.drop P (wt Q b) (charges m α b (κ/(1+q))) := by
  classical
  obtain ⟨M,hM,harch⟩ := arch_exists R Q α hR hm hk hb hq
  have ht : 0 < κ/b := by positivity
  exact estimate hb hk hM
    (R.debit_transfer h V ht _ (charges_zero m α b (κ/(1+q)))
      (charges_mono m α hb (by positivity)))
    (h.pf R.trial _ V ht M
      (fun σ => extend X (wt (shift Q κ α (ρ σ)) b) 0)
      (fun _ => extend X (wt Q b) 0)
      q hq id harch)
end Rig
end

open Gauss Cone OAI.NumberTheory.Transcendence.Arith Finset Asymptotic Filter Topology
open scoped BigOperators
variable {K A S : Type} [Field K] [NumberField K] [Field A]
variable {e : K →+* A} {P : System e} (Z : Zoom P)
variable {ι : S → Type} [Fintype S] [∀ s, Fintype (ι s)]
variable {X : ℕ → Type} (R : ∀ n, Rig A (X n) ι) [∀ n, Nonempty (X n)]
variable (Q : ∀ s, ι s → ℝ)
section
variable [∀ n, Finite (X n)]
def frozen : Asymptotic Z.U := mk Z.U fun j => (R (Z.b j)).cold P (wt Q (Z.b j))
lemma frozen_eq (h : P.Valid) (v : FinPlace K) :
    frozen Z R Q =
      mk Z.U fun j => (R (Z.b j)).bid P.arena (P.lab (Z.cold v j)) (wt Q (Z.b j)) :=
  mk_eq.mpr (Z.loss_cold h v (fun n => (R n).trial) (fun n => extend _ (wt Q n) 0))

lemma frozen_scale (h : P.Valid) {g : ℝ} (hg : 0 < g) :
    frozen Z (fun n => (R n).scale g) (g • Q) = g • frozen Z R Q := by
  rw [frozen, frozen, ← mk_const_mul]
  apply congrArg
  funext j
  rw [← (R (Z.b j)).cold_scale h _ hg]
  apply congrArg
  funext s i
  exact mul_div_assoc ..

def warm {v : FinPlace K} {κ : ℝ} (z : Z.Z v κ) : Asymptotic Z.U :=
  mk Z.U fun j => (R (Z.b j)).bid P.arena (P.lab (Z.pr z j)) (wt Q (Z.b j))
lemma warm_le (h : P.Valid) {v : FinPlace K} {κ : ℝ} (hk : 0 < κ) (z : Z.Z v κ) :
    warm Z R Q z ≤ frozen Z R Q := by
  exact monotone_mk fun j => (h.dominated _ _ (div_pos hk (Nat.cast_pos.mpr (Z.b_pos j))) _)

private lemma debit_lower (h : P.Valid) (V : Finset (FinPlace K))
    {κ : ℝ} (hk : 0 < κ) (g : ∀ v, Z.Z v κ → ℝ) (hb : ∀ v ∈ V, Mean.Bdd (g v))
    (hg : ∀ v ∈ V, ∀ z, const Z.U (g v z) ≤ frozen Z R Q - warm Z R Q z) :
    const Z.U (∑ v ∈ V, v.place.weight * Z.mean v κ (g v)) ≤
      mk Z.U fun j => (R (Z.b j)).debit P V (κ/Z.b j) (wt Q (Z.b j)) 0 := by
  unfold Rig.debit
  rw [map_sum, mk_sum]
  refine sum_le_sum fun v hv => ?_
  rw [const_mul, mk_const_mul]
  apply smul_le_smul_of_nonneg_left _ v.place.weight_pos.le
  rw [← mk_const, mk_le]
  have ht (j) : 0 < κ / Z.b j := div_pos hk (Nat.cast_pos.mpr (Z.b_pos j))
  refine Z.fatou _ (fun j => h.bdd _ _ _ (ht j)) (fun j => h.nonneg _ _ (ht j))
    (hb v hv) (fun z => ?_)
  specialize hg v hv z
  rw [frozen, warm, ← mk_const, ← mk_sub] at hg
  exact mk_le.mp hg

open Real
/-- The fee per unit. -/
def rate (α : ℝ) := α + (1-eulerMascheroniConstant)/2 + exp (-2*α)/2

/-- Penalty loss per unit. -/
def lossRate (α : ℝ) := α - eulerMascheroniConstant/2 + exp (-2*α)/2
def Payable (m : S → ℝ) : Prop :=
  ∀ α ε : ℝ, 0 < ε →
    (mk Z.U fun j =>
      (R (Z.b j)).drop P (wt Q (Z.b j)) (charges m α (Z.b j) ε)) ≤
        const Z.U (ε * ∑ s, m s * lossRate α)
end

private lemma arch_expect {I J : Type} [Fintype I] (U : Ultrafilter J) (f : J → I → ℝ) (F : I → ℝ)
    (h : ∀ i, mk U (fun j => f j i) ≤ const U (F i)) :
    mk U (fun j => 𝔼 i, f j i) ≤ const U (𝔼 i, F i) := by
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  rw [mk_const_mul, const_mul]
  apply smul_le_smul_of_nonneg_left _ (by positivity)
  simp_all [mk_sum, map_sum, sum_le_sum]

private lemma close {a c κ W x y : ℝ} (h : ∀ q : ℝ, 0 ≤ q → a ≤ c + κ*x + (1+q+W) * (κ/(1+q) * y)) :
    a ≤ c + κ*(x+y) := by
  have ht : Tendsto (fun q : ℝ => κ/(1+q)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop _ tendsto_id)
  have ht' : Tendsto (fun q => c + κ*(x+y) + W * (κ/(1+q) * y)) atTop (𝓝 (c + κ*(x+y))) := by
    simpa using ((ht.mul_const y).const_mul W).const_add (c + κ*(x+y))
  refine ge_of_tendsto ht' ?_
  filter_upwards [eventually_ge_atTop 0] with q hq
  exact (h q hq).trans_eq (by field_simp; ring)
variable [∀ n, Fintype (X n)]
private lemma dim_vanish
    (hX : Tendsto (fun n => Real.log (Nat.card (X n)) / n) atTop (𝓝 0)) (κ : ℝ) :
    (mk Z.U fun j => κ/Z.b j * (R (Z.b j)).trial.dim) = 0 := by
  rw [mk_eq_zero]
  have h := (hX.comp Z.tendsto_b).const_mul (κ * (1 + Fintype.card S))
  rw [mul_zero] at h
  refine h.congr (fun j => ?_)
  rw [Function.comp_apply, Rig.trial_dim]
  grind

theorem pf [Costs] (h : P.Valid) {m : S → ℝ} (hm : ∀ s, 0 < m s) (hp : Payable Z R Q m)
    (hX : Tendsto (fun n => Real.log (Nat.card (X n)) / n) atTop (𝓝 0))
    {ρ : (K →+* ℂ) → ∀ s, ι s → ℝ} (hR : ∀ n, (R n).RMS e ρ)
    (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ) (α : ℝ)
    (g : ∀ v, Z.Z v κ → ℝ) (hb : ∀ v ∈ V, Mean.Bdd (g v))
    (hg : ∀ v ∈ V, ∀ z, const Z.U (g v z) ≤ frozen Z R Q - warm Z R Q z) (H : (K →+* ℂ) → ℝ)
    (hH : ∀ σ, frozen Z R (shift Q κ α (ρ σ)) - frozen Z R Q ≤ const Z.U (H σ)) :
    ∑ v ∈ V, v.place.weight * Z.mean v κ (g v) ≤
      (𝔼 σ, H σ) + κ * ∑ s, m s * rate α := by
  have split : (∑ s, m s * rate α) = (∑ s, m s/2) + ∑ s, m s * lossRate α := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    unfold rate lossRate
    ring
  rw [split]
  refine close (W := ∑ v ∈ V, v.place.weight) fun q hq => ?_
  apply (const_le (u := Z.U)).mp
  refine (debit_lower Z R Q h V hk g hb hg).trans ?_
  refine (monotone_mk fun j =>
    (R (Z.b j)).empirical h V Q α (hR _) hm hk (Nat.cast_pos.mpr (Z.b_pos j)) hq).trans ?_
  rw [mk_add, mk_add, mk_add, dim_vanish Z R hX, add_zero, map_add, map_add]
  apply add_le_add
  · apply add_le_add
    · apply arch_expect
      intro σ
      rw [mk_sub]
      exact hH σ
    · rw [mk_const]
  · rw [mk_const_mul, const_mul]
    exact smul_le_smul_of_nonneg_left (hp α _ (by positivity))
      (add_nonneg (by positivity) (sum_nonneg fun v _ => v.place.weight_pos.le))
end OAI.NumberTheory.Beal.PowerPrice
end
end
