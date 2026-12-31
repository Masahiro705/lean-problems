import S4Lean.Basic
import S4Lean.IntegerCounting

/-!
# A weighted collision on a forest

The selected rows already have central counts, so assign them unit weight.
Only the remaining rows enter the bound on the mean cost.
-/

namespace Sigma4.Forest
open Finset

variable {I R J U : Type} [Fintype I] [Fintype R] [Fintype J] [Fintype U]
  [DecidableEq R] [DecidableEq J] (T : Forest I R J)

theorem forest_collision {d : U → ℕ} (row : ∀ u, Fin (d u) → I)
    (W : ∀ u, Fin (d u + 1) → ℕ) (cost : U → T.Input → ℕ) (bound : U → ℕ)
    (C D : ℕ)
    (point : ∀ u x, 2 ^ (24 * 4096) ≤ W u (T.regular (row u) x) ^ 4096 * 2 ^ cost u x)
    (mean : ∀ u, ∑ x, cost u x ≤ Fintype.card T.Input * bound u)
    (total : (∏ j, spread (T.t j)) * (∏ u, ∑ y, W u y) ≤
      (2 ^ Fintype.card R * ∏ j, (spread (T.t j) * (T.t j + 1).choose ((T.t j + 1)/2)) / 2) * 2 ^ D)
    (rounding : ∑ u, bound u < C * 4096)
    (budget : D + C = Fintype.card U * 24) :
    ∃ x y : I → Bool, x ≠ y ∧ ∀ q, ones (fun k => x (T.rowMap row q k)) =
        ones (fun k => y (T.rowMap row q k)) := by
  classical
  let w : ∀ q : J ⊕ U, Fin (T.outSize d q) → ℕ
    | .inl _ => fun _ => 1
    | .inr u => W u
  have h : ¬ Function.Injective (T.out row) := by
    apply Short.coordinate_collision (T.out row) w (Sum.elim (fun _ _ => 0) cost)
      (Sum.elim (fun _ => 0) (fun _ => 24)) (Sum.elim (fun _ => 0) bound) 4096 C D
    · rintro (j|u) x
      · simp [w]
      · simpa only [Sum.elim_inr, w, out] using point u x
    · rintro (j|u)
      · simp
      · exact mean u
    · have masks (t : ℕ) : Fintype.card (Mask t) =
          (spread t * (t + 1).choose ((t + 1)/2)) / 2 := by
        unfold spread
        rw [← card_mask, Nat.mul_div_cancel_left _ (by decide)]
      rw [Fintype.prod_sum_type, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_pi]
      have mass (j : J) : (∑ y, w (.inl j) y) = spread (T.t j) := by
        change (∑ _ : Fin (spread (T.t j)), (1 : ℕ)) = _
        simp
      simp_rw [mass, masks]
      exact total
    · simpa [Fintype.sum_sum_type] using rounding
    · simpa [Fintype.sum_sum_type] using budget
  obtain ⟨a, b, eq, ne⟩ := Function.not_injective_iff.mp h
  refine ⟨T.bits a, T.bits b, T.bits_inj.ne ne, ?_⟩
  rintro (j|u)
  · exact T.centralCount_eq j (congrFun eq (.inl j))
  · exact congrArg Fin.val (congrFun eq (.inr u))

end Sigma4.Forest
