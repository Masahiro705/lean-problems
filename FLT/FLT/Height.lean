-- Adapted for lean-problems/FLT from FLTspeedrun proof-lines (Apache-2.0). See NOTICE.
/-
Adapted from OpenAI's Cyclic/Rational.lean and Cyclic/FiberNumbers.lean
at d8a83e95f278. Apache-2.0. ShortFLT9 modifies the proof to retain only the square construction
and exploit the stronger order hypotheses available in Fermat's equation.
-/
module
import Mathlib.Data.Nat.Factorization.Basic
public import FLT.Height.Parameters
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.Beal.Cyclic.Fiber
open Real Shape
private lemma expense_two : expense ≤ 2.112 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ) < 4.001 / 2^2 by norm_num)
  rw [log_div (by positivity) (by positivity), log_pow] at h
  norm_num [expense, budget, q, max_def] at *
  split <;> linarith only [h, log_two_lt_d9]

variable {U V m : ℕ}
private def ν (p : Nat.Primes) (U : ℕ) : ℝ := U.factorization p.val
private lemma ν_order (p : Nat.Primes) (U : ℕ) {k : ℕ} (h : k ≤ m) :
    ν p (U^m) = 0 ∨ (k : ℝ) ≤ ν p (U^m) := by
  simp only [ν, Nat.factorization_pow, _root_.smul_apply, smul_eq_mul]
  by_cases h0 : U.factorization p.val = 0
  · simp [h0]
  · exact .inr (Nat.cast_le.mpr (h.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h0))))

private lemma ν_min (p : Nat.Primes) (hu : 0 < U) (hv : 0 < V) (h : U.Coprime V) :
    min (ν p U) (ν p V) = 0 := by
  unfold ν
  rw [← Nat.cast_min]
  change ((((U.factorization ⊓ V.factorization) : ℕ →₀ ℕ) p.val : ℕ) : ℝ) = 0
  simp [← Nat.factorization_gcd hu.ne' hv.ne', h.gcd_eq_one]

private lemma pays_int (p : Nat.Primes) (pos : 0 < U) {X : ℤ} (absEq : X.natAbs = U)
    (full : ν p U = 0 ∨ ((4:ℕ):ℝ) ≤ ν p U) : Pays (X : PadicAlgCl p.val) (ν p U) := by
  have ne : X ≠ 0 := by omega
  have one : JExact (X : PadicAlgCl p.val) (ν p U) (ν p U - 1) := by
    rw [ν, Nat.factorization_def U p.property, ← absEq]
    exact .intCast ne
  refine ⟨Nat.cast_nonneg _, one, ?_⟩
  rcases full with e | large
  · simpa [e] using (JBound.intCast X).exact one.val
  · exact one.mono (by push_cast at large; linarith)

/-- At a putative large solution the square construction charges at most
half the log height plus a constant, against the stronger local slope. -/
private theorem bound_for (s : Gauge) (global : Global Shape.Local)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (h : (a^m).Coprime (b^m))
    (eq : c^m = a^m + b^m) (hm : s.k ≤ m) (he : s.loss = 1 ∨ 2 ∣ c) : c^m < 2^s.bits := by
  by_contra! ge
  let U := a^m
  let V := b^m
  let T := c^m
  have hu : 0 < U := pow_pos ha _
  have hv : 0 < V := pow_pos hb _
  have tp : 0 < T := by rw [show T = U + V from eq]; omega
  change T = U + V at eq
  have top : log (√(U:ℝ) + √(V:ℝ)) ≤ (log 2 + log T)/2 := by
    rw [← log_mul (by norm_num) (by positivity), ← log_sqrt (by positivity), eq, Nat.cast_add]
    refine log_le_log (by positivity) (le_sqrt_of_sq_le ?_)
    linarith only [sq_nonneg (√(U:ℝ) - √(V:ℝ)),
      sq_sqrt (Nat.cast_nonneg U), sq_sqrt (Nat.cast_nonneg V)]
  let X : ℤ := U
  let Y : ℤ := -(V:ℤ)
  have absX : X.natAbs = U := by simp [X]
  have absY : Y.natAbs = V := by simp [Y]
  have diff : X - Y = T := by simp [X, Y, eq]
  have low : s.bits * log 2 ≤ log T := by
    have h := log_le_log (by positivity : (0:ℝ) < 2^s.bits) (show (2:ℝ)^s.bits ≤ T by exact_mod_cast ge)
    rw [log_pow] at h
    exact_mod_cast h
  have fac : 9 ≤ (log 2 + log T) / 2 := by linarith only [s.size, low]
  have loss : HasPrimeSum (fun p => wild p.val) (log 2) := HasPrimeSum.two
  have net := ((HasPrimeSum.factorization T).const_mul s.slope).sub (loss.const_mul s.loss)
  have estimate : s.slope * log T ≤ (log 2 + log T)/2 + (log 2 + max 0 (log 4.001 + budget q) + s.loss * log 2) := by
    rw [← add_assoc, ← add_assoc, ← sub_le_iff_le_add, ← net.eq]
    refine global X Y q _ _ (by omega) (by omega) one_lt_q le_rfl net.fin ?_ ?_
      fac
    · have norm (z : ℤ) : ‖(z:ℂ)‖ = z.natAbs := by simp
      rwa [norm, norm, absX, absY]
    · intro p
      have h4 : 4 ≤ m := le_trans (by decide : 4 ≤ 5) (s.lower.trans hm)
      have inp : Input s (X : PadicAlgCl p.val) Y (s.slope * ν p T) := by
        refine .mk (pays_int p hu absX (ν_order p a h4)) (pays_int p hv absY (ν_order p b h4))
          (ν_min p hu hv h) ?_ ?_ rfl
        · rw [← Int.cast_sub, diff, Int.cast_natCast, ν, Nat.factorization_def _ p.property]
          exact .natCast tp.ne'
        rcases ν_order p c hm with h0 | hk
        · refine .inl ⟨h0, he.imp_right fun hc e => ?_⟩
          have dv : p.val ∣ T := e.symm ▸ hc.trans (dvd_pow_self c (by omega : m ≠ 0))
          have pos : 0 < ν p T := Nat.cast_pos.mpr (p.property.factorization_pos_of_dvd tp.ne' dv)
          exact pos.ne' h0
        · exact .inr hk
      exact ⟨inp.primitive, fun r hr => inp.gain hr⟩
  have cost := expense_two
  unfold expense at cost
  linarith only [estimate, cost, s.cutoff,
    mul_le_mul_of_nonneg_left low (sub_nonneg.mpr s.grow)]

public theorem fermat_bound (global : Global Shape.Local)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (h : (a^m).Coprime (b^m))
    (eq : c^m = a^m + b^m) (hm : 5 ≤ m) : c^m < 2^70 :=
  bound_for five global ha hb h eq hm (.inl rfl)

public theorem fermat_bound_seven (global : Global Shape.Local)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (h : (a^m).Coprime (b^m))
    (eq : c^m = a^m + b^m) (hm : 7 ≤ m) : c^m < 2^47 :=
  bound_for seven global ha hb h eq hm (.inl rfl)

public theorem fermat_bound_even_sharp (global : Global Shape.Local)
    {a b c m : ℕ} (ha : 0 < a) (hb : 0 < b) (h : (a^m).Coprime (b^m))
    (eq : c^m = a^m + b^m) (hm : 7 ≤ m) (he : 2 ∣ c) : c^m < 2^40 :=
  bound_for sharpEven global ha hb h eq hm (.inr he)

end OAI.NumberTheory.Beal.Cyclic.Fiber
end
