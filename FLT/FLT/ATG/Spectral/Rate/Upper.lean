-- Consolidated from FLTspeedrun proof-lines for lean-problems/FLT (Apache-2.0). See NOTICE.
module
public import FLT.ATG.Spectral.Rate

section
-- Revised for ShortFLT9, adapted from OpenAI.
namespace OAI.NumberTheory.Beal.Rate.Ladder
open Real
/-- Number of steps per unit exponent. -/
@[expose] public def res : ℤ := 1000000
public section
noncomputable section
variable (s : Rate)
def step : ℝ := log (s.r 1) / res
theorem step_big : 10^24 ≤ step s := by
  have hr : (res : ℝ) = 10^6 := by norm_num [res]
  rw [step, hr, le_div_iff₀ (by positivity : (0 : ℝ) < 10^6)]
  simpa only [← pow_add] using s.log_big'

/-- A geometric scale finer than `s.r`, with at least a factor of 10^30
between consecutive entries. -/
def L (i : ℤ) := exp (i * step s)
theorem L_pos (i) : 0 < L s i := exp_pos _
theorem L_strictMono : StrictMono (L s) := fun _ _ h =>
  exp_lt_exp.mpr (mul_lt_mul_of_pos_right (Int.cast_lt.mpr h)
    (lt_of_lt_of_le (by norm_num) (step_big s)))

theorem L_zero : L s 0 = 1 := by simp [L]
theorem L_neg (i) : L s (-i) = (L s i)⁻¹ := by simp [L, exp_neg]
theorem L_add (i j) : L s (i+j) = L s i * L s j := by
  rw [L, Int.cast_add, add_mul, exp_add]; rfl

theorem L_one_big : 10^30 ≤ L s 1 := by
  rw [L, Int.cast_one, one_mul]
  have h := step_big s
  nlinarith [quadratic_le_exp_of_nonneg (show 0 ≤ step s by linarith)]

theorem L_gap {i j} (h : i < j) : 2 * L s i ≤ L s j := by
  refine le_trans ?_ ((L_strictMono s).monotone (show 1 + i ≤ j by omega))
  rw [L_add]
  exact mul_le_mul_of_nonneg_right ((by norm_num : (2 : ℝ) ≤ 10^30).trans
    (L_one_big s)) (L_pos ..).le

theorem L_rate (k : ℤ) : s.r k = L s (k*res) := by
  apply log_injOn_pos (s.r_pos k) (L_pos ..)
  rw [L, log_exp, s.log_r, step, Int.cast_mul, mul_assoc,
    mul_div_cancel₀ _ (by norm_num [res] : (res:ℝ) ≠ 0)]
end
end
end OAI.NumberTheory.Beal.Rate.Ladder

end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-! Internal ladder rounding lemmas for the rates tactic: signed upper bounds. -/

namespace OAI.NumberTheory.Beal.Rate.Ladder
open Real
@[expose] public section
/-- A signed ladder rung, zero or positive infinity. -/
inductive U where
  | pos (i : ℤ)
  | zero
  | neg (i : ℤ)
  | any
  deriving BEq, Inhabited

namespace U
/-- Upper bound denoted. -/
def B (s : Rate) (x : ℝ) : U → Prop
  | pos i => x ≤ L s i
  | zero => x ≤ 0
  | neg i => x ≤ -L s i
  | any => True

variable {s : Rate} {x y : ℝ}
theorem B.mono {u : U} (hy : u.B s y) (h : x ≤ y) : u.B s x := by
  cases u <;> simp [B] at * <;> exact h.trans hy

def le : U → U → Bool
  | any, any => true
  | any, _ => false
  | pos i, pos j => decide (i ≤ j)
  | pos _, any => true
  | pos _, _ => false
  | zero, neg _ => false
  | zero, _ => true
  | neg i, neg j => decide (j ≤ i)
  | neg _, _ => true

def max (u v : U) := if u.le v then v else u
def min (u v : U) := if u.le v then u else v
theorem B.weaken {u v : U} (h : u.B s x) (hl : u.le v = true) : v.B s x := by
  cases u <;> cases v <;> simp [le, B] at *
  all_goals first | exact h.trans ((L_strictMono s).monotone hl)
                  | exact h.trans (neg_le_neg ((L_strictMono s).monotone hl))
                  | grind [L_pos]

variable {u v : U}
theorem B.min_same (hu : u.B s x) (hv : v.B s x) : (u.min v).B s x := by
  unfold min; split <;> assumption

theorem B.max_left (hu : u.B s x) : (u.max v).B s x := by
  unfold max
  split
  · exact hu.weaken ‹_›
  · exact hu

theorem B.max_right (hv : v.B s x) : (u.max v).B s x := by
  unfold max
  split
  · exact hv
  next h =>
    apply hv.weaken
    cases u <;> cases v <;> simp [le] at h ⊢ <;> exact h.le

def addMixed (i j : ℤ) : U :=
  if i < j then neg (j - 1) else if j < i then pos i else zero
theorem addMixed_B (s : Rate) (i j : ℤ) : B s (L s i + -L s j) (addMixed i j) := by
  unfold addMixed
  split
  · next h =>
      have h₁ := (L_strictMono s).monotone (show i ≤ j-1 by omega)
      have h₂ := L_gap s (show j-1 < j by omega)
      grind [B]
  split
  · exact add_le_of_nonpos_right (neg_nonpos.mpr (L_pos ..).le)
  · rw [show i = j by omega, add_neg_cancel]
    exact le_refl _

def add : U → U → U
  | any, _ => any
  | zero, y => y
  | pos _, any => any
  | pos i, zero => pos i
  | pos i, pos j => pos (Max.max i j + 1)
  | pos i, neg j => addMixed i j
  | neg _, any => any
  | neg i, zero => neg i
  | neg i, pos j => addMixed j i
  | neg i, neg j => neg (Max.max i j)

theorem B.add (hx : u.B s x) (hy : v.B s y) : (u.add v).B s (x+y) := by
  cases u <;> cases v <;> simp [U.add, B] at * <;> try grind
  · rename_i i j
    have h := L_gap s (show Max.max i j < Max.max i j + 1 by omega)
    rw [two_mul, (L_strictMono s).monotone.map_max] at h
    grind
  · exact (addMixed_B _ _ _).mono (add_le_add hx hy)
  · rw [add_comm]
    exact (addMixed_B _ _ _).mono (add_le_add hy hx)
  · rw [(L_strictMono s).monotone.map_max]
    grind [L_pos]

/-- Product upper bound, assuming the left factor nonnegative and right bounded above.
Left lower bound supplied as a bound for its negative. -/
def mulNN (lx ux uy : U) : U :=
  if ux.le zero then zero  -- left zero
  else match uy with
    | any => any
    | pos j => match ux with
      | pos i => pos (i+j)
      | _ => any
    | zero => zero
    | neg j => match lx with
      | neg i => neg (i+j)
      | _ => zero

theorem mulNN_B {lx ux uy : U} (hx : 0 ≤ x) (l : lx.B s (-x)) (u : ux.B s x) (v : uy.B s y) :
    (mulNN lx ux uy).B s (x*y) := by
  unfold mulNN
  split
  · next h => simp [B, le_antisymm (u.weaken h) hx]
  cases uy
  case any => trivial
  case pos j =>
    cases ux <;> simp [B, L_add] at u v ⊢
    exact (mul_le_mul_of_nonneg_left v hx).trans (mul_le_mul_of_nonneg_right u (L_pos ..).le)
  case zero => exact mul_nonpos_of_nonneg_of_nonpos hx v
  case neg j =>
    have h : x*y ≤ -(x * L s j) := by
      simpa using mul_le_mul_of_nonneg_left (show y ≤ -L s j from v) hx
    have hj := L_pos s j
    cases lx <;> simp [B, L_add] at l ⊢
    case neg i => exact h.trans (neg_le_neg (mul_le_mul_of_nonneg_right l hj.le))
    all_goals exact h.trans (neg_nonpos.mpr (mul_nonneg hx hj.le))

def mul (lx ux ly uy : U) : U :=
  if lx.le zero then mulNN lx ux uy
  else if ux.le zero then mulNN ux lx ly
  else (mulNN lx ux uy).max (mulNN ux lx ly)

theorem mul_B {lx ux ly uy : U}
    (h1 : lx.B s (-x)) (h2 : ux.B s x) (h3 : ly.B s (-y)) (h4 : uy.B s y) :
    (mul lx ux ly uy).B s (x*y) := by
  have hm (hx : x ≤ 0) : (mulNN ux lx ly).B s (x*y) := by
    rw [← neg_mul_neg]
    exact mulNN_B (neg_nonneg.mpr hx) (by rwa [neg_neg]) h1 h3
  unfold mul
  split
  · next h => exact mulNN_B (neg_nonpos.mp (h1.weaken h)) h1 h2 h4
  split
  · next h => exact hm (h2.weaken h)
  rcases le_total 0 x with hx|hx
  · exact (mulNN_B hx h1 h2 h4).max_left
  · exact (hm hx).max_right

/-- Reciprocal upper bound. -/
def inv (l u : U) : U :=
  match l with
  | neg i => pos (-i)
  | pos i =>
    match u with
    | neg _ => neg (-i)
    | zero => zero
    | _ => any
  | _ => if u.le zero then zero else any

theorem inv_B {l u : U} (h : l.B s (-x)) (h' : u.B s x) : (inv l u).B s x⁻¹ := by
  cases l <;> cases u <;> simp [inv, le, B, L_neg] at * <;>
    first | exact inv_anti₀ (L_pos ..) h | try grind [L_pos]
  rename_i i j
  have hp : 0 < -x := by grind [L_pos]
  simpa using neg_le_neg (inv_anti₀ hp h)

/-- Nonpositive difference test. For bounds `u` on x and `v` on −y.
Must avoid addition rounding loss; add nonpositive iff sum. -/
def nonpos (u v : U) : Bool := (u.add v).le zero
theorem B.nonpos (hx : u.B s x) (hy : v.B s (-y)) (h : nonpos u v) : x ≤ y :=
  sub_nonpos.mp ((hx.add hy).weaken h)
def negative (u : U) : Bool :=
  match u with
  | neg _ => true
  | _ => false

theorem B.negative (hx : u.B s x) (h : u.negative) : x < 0 := by
  cases u <;> simp [U.negative] at h
  exact lt_of_le_of_lt hx (neg_neg_of_pos (L_pos ..))
end U
end
end OAI.NumberTheory.Beal.Rate.Ladder

end
