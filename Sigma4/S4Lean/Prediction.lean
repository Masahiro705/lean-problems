import S4Lean.Repeated
import S4Lean.Triple
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A triple reports the sign of its majority. Its two children use that
report throughout the matrix. A row can use many reports, and the same
report may occur in many rows. No independence of reports is assumed. -/

namespace Sigma4.Layout
open Finset Forest
noncomputable section
variable {n r g : ℕ} (s : Layout n r g) (h : s.valid = true)

include h in
theorem origin_eq (i : Fin n) :
    (match s.origin i with
    | .inl l => s.root l
    | .inr e => s.child e.1 e.2) = i := by
  simp only [valid, Bool.and_eq_true, every_iff, beq_iff_eq] at h
  exact h.1.2 i

def tree (ok : s.valid = true) : Forest (Fin n) (Fin r) (Fin g) := by
  have source := s.origin_eq ok
  simp only [valid, Bool.and_eq_true, every_iff, beq_iff_eq, decide_eq_true_eq, total_eq] at ok
  refine ⟨s.t, s.root, s.parent, s.child, s.level, s.color, ?_, ?_,
    fun j k => (ok.2 j k).1, fun j k => (ok.2 j k).2⟩
  · simpa only [Fintype.card_fin] using ok.1.1
  · intro i
    specialize source i
    cases e0 : s.origin i with
    | inl l => rw [e0] at source; exact Or.inl ⟨l, source.symm⟩
    | inr e => rw [e0] at source; exact Or.inr ⟨e.1, e.2, source.symm⟩

abbrev Reports := ∀ j, Fin (spread (s.t j))

def forecast (b : s.Reports) (i : Fin n) : ℝ :=
  match s.origin i with
  | .inl _ => 0
  | .inr e => if s.t e.1 = 2 then 2 * ((b e.1).val : ℝ) - 1 else 0

def error (x : (s.tree h).Input) (i : Fin n) : ℝ :=
  3 * sign ((s.tree h).bits x i) - s.forecast ((s.tree h).centralCount x) i

theorem toggle (c : ℕ) (x : (s.tree h).Input) (i : Fin n) :
    s.error h ((s.tree h).flip c x) i =
      if s.color i = c then -s.error h x i else s.error h x i := by
  let T := s.tree h
  have flip : s.forecast (T.centralCount (T.flip c x)) i =
      if s.color i = c then -s.forecast (T.centralCount x) i
      else s.forecast (T.centralCount x) i := by
    have orig := s.origin_eq h i
    unfold forecast
    cases e : s.origin i with
    | inl l => simp
    | inr a =>
      dsimp only
      split
      · rename_i ht
        rw [e] at orig
        have same : T.color (T.parent a.1) = s.color i :=
          (T.same a.1 a.2).trans (congrArg s.color orig)
        have eq := T.signal_flip a.1 ht c x
        rw [same] at eq
        exact eq
      · simp
  unfold error
  rw [T.bits_flip, flip]
  change (3:ℝ) * sign (decide (s.color i = c) ^^ T.bits x i) - _ = _
  by_cases hc : s.color i = c
  · simp only [hc, ite_true, decide_true, Bool.true_xor]
    cases T.bits x i <;> simp [sign] <;> ring
  · simp [hc, T]

theorem energy (i : Fin n) :
    ∑ x, (s.error h x i)^2 ≤ (Fintype.card (s.tree h).Input : ℝ) * s.charge i := by
  let T := s.tree h
  have base : (∑ x : T.Input, (3 * sign (T.bits x i) - 0)^2) =
      (Fintype.card T.Input : ℝ) * 9 := by
    have sq (p : Bool) : (3 * sign p - 0)^2 = 9 := by cases p <;> norm_num [sign]
    simp only [sq, sum_const, card_univ, nsmul_eq_mul]
  have orig := s.origin_eq h i
  unfold error forecast charge
  cases e : s.origin i with
  | inl l => simpa using base.le
  | inr a =>
    dsimp only
    by_cases ht : s.t a.1 = 2
    · rw [e] at orig
      simp only [ht, ite_true, Nat.cast_ofNat]
      rw [← show s.child a.1 a.2 = i from orig]
      exact (T.triple_moment a.1 a.2 ht).le
    · simpa [ht] using base.le

end
end Sigma4.Layout

namespace Sigma4.Witness
open Finset Forest
noncomputable section
variable {n r g u : ℕ} (w : Witness n r g u)

def predict (b : w.layout.Reports) (v : Fin u) : ℝ :=
  (∑ k, w.layout.forecast b (w.row v k)) / 3

theorem moment (h : w.layout.valid = true) (v : Fin u)
    (run : spans (w.d v) (w.layout.color ∘ w.row v) (w.lo v) (w.hi v) = true) :
    let T := w.layout.tree h
    ∑ x : T.Input,
      (2 * ((T.regular (w.row v) x).val:ℝ) - w.d v - w.predict (T.centralCount x) v)^2 ≤
      (Fintype.card T.Input : ℝ) * ((w.budget v : ℝ) / 9) := by
  let T := w.layout.tree h
  let S := fun x k => T.bits x (w.row v k)
  have center (x : T.Input) : ∑ k, sign (S x k) =
      2 * ((T.regular (w.row v) x).val:ℝ) - w.d v := by
    have point (b : Bool) : sign b = 2 * ((if b then 1 else 0 : ℕ) : ℝ) - 1 := by
      cases b <;> norm_num [sign]
    simp only [point, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, sum_const,
      card_univ, nsmul_eq_mul, mul_one, Fintype.card_fin]
    rfl
  have eq (x : T.Input) : (∑ k, w.layout.error h x (w.row v k))^2 =
      9 * (2 * ((T.regular (w.row v) x).val:ℝ) - w.d v - w.predict (T.centralCount x) v)^2 := by
    simp only [Layout.error, sum_sub_distrib, ← mul_sum, predict]
    rw [← center]
    dsimp [T, S]
    ring
  have m := repeated_moment (w.d v) _ _ _ (w.layout.charge ∘ w.row v)
    (fun x k => w.layout.error h x (w.row v k)) T.flip
    (fun c x k => w.layout.toggle h c x (w.row v k))
    (fun k => w.layout.energy h (w.row v k)) run
  simp_rw [eq] at m
  rw [← mul_sum] at m
  have high : 9 * (∑ x : T.Input, (2 * ((T.regular (w.row v) x).val:ℝ) - w.d v -
      w.predict (T.centralCount x) v)^2) ≤ (Fintype.card T.Input : ℝ) * w.budget v :=
    m.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_right _ _)) (Nat.cast_nonneg _))
  change (∑ x : T.Input, (2 * ((T.regular (w.row v) x).val:ℝ) - w.d v -
      w.predict (T.centralCount x) v)^2) ≤ (Fintype.card T.Input : ℝ) * ((w.budget v : ℝ) / 9)
  linarith

end
end Sigma4.Witness
