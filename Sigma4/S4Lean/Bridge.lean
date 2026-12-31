import S4Lean.Selection
import S4Lean.Repeated
import S4Lean.Tree

/-! Apply integer weighted counting to the rows decoded from an arbitrary witness. -/
namespace Sigma4.Witness

variable {n r g u : ℕ} (w : Witness n r g u)

theorem weight_bound {table : ℕ → ℕ} (h : tableOK table = true) (k : ℕ) :
    2 ^ (24 * 4096) ≤ weight table k ^ 4096 * 2 ^ k := by
  unfold weight
  split
  · rename_i hk
    simp only [tableOK, every_iff, decide_eq_true_eq] at h
    simpa only using h ⟨k, hk⟩
  · rename_i hk
    rw [one_pow, one_mul]
    apply Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    exact Nat.le_of_not_gt hk

theorem select (hs : w.shape.check = true) (hp : w.checkPrice = true) :
    ∃ x y : Fin n → Bool, x ≠ y ∧ ∀ q,
      ones (fun k => x ((w.shape.tree hs).rowMap w.row q k)) =
      ones (fun k => y ((w.shape.tree hs).rowMap w.row q k)) := by
  simp only [checkPrice, Bool.and_eq_true, decide_eq_true_eq, every_iff] at hp
  obtain ⟨⟨⟨⟨hwt, spans⟩, avg⟩, gap⟩, mass_le⟩ := hp
  let T := w.shape.tree hs
  let K (v : Fin u) (j : Fin (w.d v + 1)) := penalty (w.d v) (w.slope v) j.val
  refine T.forest_collision w.row (fun v j => weight w.table (K v j))
    (fun v x => K v (T.regular (w.row v) x)) w.bound 72878 2352610
    (fun _ _ => weight_bound hwt _) ?_ ?_ ?_ ?_
  · intro v
    exact repeated_moment _ _ _ _ (fun x k => T.bits x (w.row v k)) T.flip
      (fun c x k => T.bits_flip c x (w.row v k)) (T.regular (w.row v)) (fun _ => rfl)
      (w.slope v) (spans v)
  · simp only [productN_eq, mass, total_eq, maskCount, chooseFast_eq _ _ (Nat.div_le_self _ _)]
      at mass_le
    rw [Fintype.card_fin]
    simpa only [K, Forest.spread, T, Shape.tree] using mass_le
  · rwa [total_eq] at avg
  · rw [Fintype.card_fin]
    exact gap

end Sigma4.Witness
