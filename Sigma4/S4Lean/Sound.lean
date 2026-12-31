import S4Lean.Compute
import S4Lean.Moment2
import S4Lean.Quadratic

/-! The proof only uses the inequalities verified for the selected entry.
It does not require that the formula for generating charges is optimal. -/
namespace Sigma4

theorem test_sound {d c : ℕ} (h : quadraticTest d c = true) :
    quadraticCheck d c = true := by
  obtain ⟨hd, h⟩ := Bool.and_eq_true_iff.mp h
  have hd : d < 193 := of_decide_eq_true hd
  have h : cached d = some c := eq_of_beq h
  rw [cached, charges, Array.getElem?_map, Array.getElem?_range, ite_eq_left hd,
    Option.map_some, Option.getD_some, entry] at h
  split at h
  · rename_i he
    rw [← Option.some.inj h]
    exact he
  · contradiction

/-- Counting every pattern can be replaced by cancelling the mixed terms. -/
theorem cost_of_flips {A I : Type*} [Fintype A] [Fintype I]
    (d : ℕ) (bit : A → I → Bool) (flip : I → A ≃ A)
    (hflip : ∀ (i : I) (x : A), bit (flip i x) i = !(bit x i))
    (hfix : ∀ (i j : I) (x : A), i ≠ j → bit (flip i x) j = bit x j)
    (f : A → Fin (d+1)) (hf : ∀ x, (f x).val = ∑ i, if bit x i then 1 else 0)
    (hd : Fintype.card I = d) (c : ℕ) (h : quadraticCheck d c = true) :
    ∃ w : Fin (d+1) → ℝ, (∀ b, 0 ≤ w b) ∧ (∑ b, w b ≤ 1) ∧ (∀ x, 0 < w (f x)) ∧
      ∑ x, -Real.log (w (f x)) ≤ (Fintype.card A : ℝ) * ((c : ℝ) * Real.log 2 / 256) := by
  change every (d+1) (fun j => decide (0 < mass d j) &&
    decide ((total (d+1) (mass d)) ^ 256 * 2 ^ (slope d * d) ≤
      mass d j ^ 256 * 2 ^ (c + penalty d j.val))) = true at h
  simp only [every_iff, Bool.and_eq_true, decide_eq_true_eq, total_eq] at h
  exact quadratic_weight_bound d f (moment2 d bit flip hflip hfix f hf hd)
    c (slope d) (mass d) (fun j => (h j).1) (fun j => (h j).2)

end Sigma4
