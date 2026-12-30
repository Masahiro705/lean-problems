-- Adapted for lean-problems/FLT from FLTspeedrun proof-lines (Apache-2.0). See NOTICE.
-- Modified local estimates and height constants for the Fermat argument.
module -- Revised for ShortFLT9, adapted from OpenAI.
public import FLT.Cyclic.Gain
public import FLT.ATG.Spectral.Jets.Peel
@[expose] public noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic
open Real Shape
namespace Fiber
def q : ℝ := 2
lemma one_lt_q : 1 < q := by norm_num [q]
def unitGain (d : ℝ) (short : Bool) : ℝ := score q (weightLog short) 1 d

/-- The larger the minimal nonzero order, the more of the depth is available.
The certificates use four fifths or six sevenths. At an active dyadic place
we reduce the allowance for ramification to 0.519. -/
structure Gauge where
  k : ℕ
  d : ℝ
  slope : ℝ
  bits : ℕ
  lower : 5 ≤ k
  reserve : ℝ
  loss : ℝ
  rlo : 3 ≤ reserve
  rhi : reserve ≤ 4
  dlow : 3 ≤ reserve * d
  dhigh : d ≤ 1
  enough : d * k ≤ (k:ℝ) - 1
  cap : slope * reserve ≤ 3/2 + loss
  gain : 2 * slope ≤ unitGain d true + unitGain d false
  grow : 1/2 ≤ slope
  size : 9 ≤ (log 2 + bits * log 2)/2
  cutoff : (log 2 + bits * log 2)/2 + 2.112 - (1 - loss) * log 2 < slope * (bits * log 2)

section
variable {p : ℕ} [Fact p.Prime]
structure Pays (X : PadicAlgCl p) (x : ℝ) : Prop where
  nonneg : 0 ≤ x
  one : JExact X x (x - 1)
  rebate : JExact X x (x - x/4)

variable {X Y : PadicAlgCl p} {x g : ℝ}
inductive Input (s : Gauge) (X Y : PadicAlgCl p) (g : ℝ) : Prop where
  | mk {t x y : ℝ} (hx : Pays X x) (hy : Pays Y y) (cop : min x y = 0)
      (ht : JExact (X - Y) t (t - 1)) (hm : t = 0 ∧ (s.loss = 1 ∨ p ≠ 2) ∨ (s.k : ℝ) ≤ t) (eq : g = s.slope*t)

lemma Input.primitive {s : Gauge} (h : Input s X Y g) : max ‖X‖ ‖Y‖ = 1 := by
  obtain ⟨hx,hy,cop,-,-,-⟩ := h
  have hm : Antitone (fun x : ℝ => (p:ℝ)^(-x)) :=
    fun _ _ le => rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fact.out : p.Prime).one_le)
      (neg_le_neg le)
  rw [hx.one.val, hy.one.val, ← hm.map_min, cop, neg_zero, rpow_zero]
end

variable {p : Nat.Primes} {X Y r : PadicAlgCl p.val} {x y t : ℝ}
private lemma inactive (hx : Pays X x) (hy : Pays Y y) (cop : min x y = 0)
    (hr : r ^ 2 = X / Y) : Local p q r (-wild p.val) := by
  have vx := hx.nonneg
  have vy := hy.nonneg
  have hp : JExact (r ^ 2) (x-y) (x-y - (x+y)/4) := by
    simpa [hr] using JExact.div_loss (hx.rebate.mono (by linarith)) (hy.rebate.mono (by linarith))
  have h := hp.of_sq (b := wild p.val) VExact.two
  rw [sub_sub _ ((x+y)/4) _] at h
  refine .inactive h rfl ?_
  have ab : |x-y| = x+y := by grind
  rw [abs_div, ab, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

/-- Spend only the depth required by both signs at the wild prime. -/
private lemma active_scale (s : Gauge) (ht : (s.k:ℝ) ≤ t) (p : Nat.Primes) :
    ∃ g : Bool → ℝ,
      (∀ (b : Bool) (r : PadicAlgCl p.val),
        JExact (r - ε b) (t - wild p.val) (t - wild p.val - 1) →
        Local p q r (g b)) ∧
      2 * (s.slope*t - s.loss * wild p.val) ≤ g true + g false := by
  have vu : 0 ≤ wild p.val ∧ wild p.val ≤ 1 := by
    unfold wild; split <;> norm_num
  have hv := mul_le_mul_of_nonneg_right s.rlo vu.1
  have hv' := mul_le_mul_of_nonneg_right s.rhi vu.1
  let z := t - s.reserve * wild p.val
  have ht5 : 5 ≤ t := (show (5:ℝ) ≤ s.k by exact_mod_cast s.lower).trans ht
  have hz : 0 ≤ z := by unfold z; linarith [vu.2]
  have hd : z*s.d ≤ t - 3*wild p.val - 1 := by
    unfold z
    linarith only [s.enough, mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr s.dhigh),
      mul_le_mul_of_nonneg_right s.dlow vu.1]
  have hd0 : 0 ≤ s.d := by nlinarith only [s.dlow, s.rlo]
  refine ⟨fun b => 2*vf p.val b + z*unitGain s.d b, ?_, ?_⟩
  · intro b r hr
    refine Local.active b z (z*s.d) hr ?_ ?_ ?_ (by positivity)
      (mul_le_of_le_one_right hz s.dhigh) ?_
    · linarith [vu.2]
    · unfold z depth
      cases b <;> simp [vf] <;> linarith [vu.1]
    · unfold depth
      cases b <;> simp [vf] <;> linarith [vu.1]
    · rw [score_scale_one _ _ _ hz]; exact le_rfl
  · have e := mul_le_mul_of_nonneg_left s.gain hz
    simp only [vf, ite_true, Bool.false_eq_true, ite_false]
    unfold z at e ⊢
    linarith only [e, mul_le_mul_of_nonneg_right s.cap vu.1]

/-- Mean local gain on the two roots. -/
lemma Input.gain {s : Gauge} {g : ℝ} (inp : Input s X Y g)
    (hr : r ^ 2 = X / Y) :
    ∃ a b, Local p q r a ∧ Local p q (-r) b ∧
      2 * (g - s.loss * wild p.val) ≤ a + b := by
  obtain @⟨t,x,y,hx,hy,cop,ht,hm,rfl⟩ := inp
  rcases hm with h0 | hm
  · refine ⟨_, _, inactive hx hy cop hr, inactive hx hy cop ((neg_sq r).trans hr), ?_⟩
    rcases h0 with ⟨h0,h|h⟩
    · rw [h0,h]; linarith
    · simp [h0, wild, h]
  have hm5 : 5 ≤ t := (show (5:ℝ) ≤ s.k by exact_mod_cast s.lower).trans hm
  -- X and Y are units here.
  have vy : y = 0 := by
    by_cases eq : x = y
    · rwa [eq, min_self] at cop
    · have e := hx.one.val.sub_of_ne hy.one.val eq
      rw [cop] at e
      linarith only [hm5, ht.val.unique e]
  have close : JExact (r ^ 2 - 1) t (t - 1) := by
    have c := ht.div_loss hy.one
    rw [sub_div, div_self hy.one.val.ne, vy, sub_zero] at c
    rwa [hr]
  obtain ⟨G, good, total⟩ := active_scale s hm p
  have v : VExact p.val (2:PadicAlgCl p.val) (wild p.val) := VExact.two
  rcases close.peel_sq_one v (by linarith only [hm5,v.two_le])
      (by linarith only [hm5,v.two_le]) with e | e
  · exact ⟨_, _, good true r e,
      good false (-r) (by simpa [ε, sub_eq_add_neg, add_comm] using e.neg), total⟩
  · rw [add_comm (G true)] at total
    exact ⟨_, _, good false r (by simpa [ε] using e),
      good true (-r) (by simpa [ε, sub_eq_add_neg, add_comm] using e.neg), total⟩

def expense : ℝ := log 2 + max 0 (log 4.001 + budget q) + log 2
end Fiber
end OAI.NumberTheory.Beal.Cyclic
