import S4Lean.Comparison
import S4Lean.Prediction
import S4Lean.Products
import S4Lean.Lucas
import S4Lean.Decode

/-! # From the checked integers to non-injectivity

The first step uses only the layout and the strict product comparison.
The second uses primality and the bijection of factor occurrences. -/
namespace Sigma4
open Finset

namespace Witness
variable {n r g u : ℕ} (w : Witness n r g u)

theorem select (ok : w.layout.valid = true) (test : w.gap = true) :
    ∃ x y : Fin n → Bool, x ≠ y ∧ ∀ q,
      ones (fun k => x (w.input q k)) = ones (fun k => y (w.input q k)) := by
  simp only [gap, Bool.and_eq_true, every_iff, decide_eq_true_eq, multiply_eq] at test
  let T := w.layout.tree ok
  let X := fun (x : T.Input) (v : Fin u) => T.regular (w.row v) x
  have fail : ¬ Function.Injective (fun x => (T.centralCount x, X x)) := by
    apply ATG.collision w.d w.budget (fun v => le_max_left _ _) _ _ w.predict
      (fun v => w.moment ok v (test.1 v))
    have count (t : ℕ) : Fintype.card (Mask t) = masks t := by
      rw [masks_eq, ← card_mask, Nat.mul_div_cancel_left _ (by decide)]
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_pi,
      Fintype.card_pi, Fintype.card_fin, Fintype.card_fin]
    simp only [count, Fintype.card_fin]
    exact test.2
  obtain ⟨a, b, eq, ne⟩ := Function.not_injective_iff.mp fail
  refine ⟨T.bits a, T.bits b, T.bits_inj.ne ne, ?_⟩
  rintro (j|v)
  · have he := T.centralCount_eq j (congrFun (congrArg Prod.fst eq) j)
    have row : w.input (.inl j) = T.groupRows j := by
      change (fun k : Fin (T.t j + 1) => Fin.cases (T.parent j) (T.child j) k) = T.groupRows j
      funext k
      refine Fin.cases ?_ (fun i => ?_) k
      · rw [Forest.groupRows, Fin.cons_zero]; rfl
      · rw [Forest.groupRows, Fin.cons_succ]; rfl
    rw [row]
    exact he
  · exact congrArg Fin.val (congrFun (congrArg Prod.snd eq) v)

theorem sound (ok : w.verify = true) :
    ¬ Function.Injective (fun n : ℕ+ => ArithmeticFunction.sigma 4 (n : ℕ)) := by
  simp only [verify, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨valid,gap⟩,slots⟩,bases⟩,cert⟩ := ok
  obtain ⟨prime, distinct⟩ := w.primes.bases n w.index cert bases
  obtain ⟨x,y,ne,eq⟩ := w.select valid gap
  simp only [incidences, Bool.and_eq_true, decide_eq_true_eq, total_eq, every_iff,
    beq_iff_eq, multiply_eq] at slots
  refine sparse_collision w.prime prime distinct w.label w.degree w.input w.width w.slot
    (fun j k => w.back j k.val) ?_ (fun i => (slots.2 i).1) (fun i => (slots.2 i).2) x y ne eq
  rw [Fintype.sum_sum_type]
  exact slots.1

end Witness

/-- No format, size, or correctness assumptions on the strings are needed. -/
theorem Packed.noninj_of_check (m p : Array String) (check : Packed.checkText m p = true) :
    ¬ Function.Injective (fun n : ℕ+ => ArithmeticFunction.sigma 4 (n : ℕ)) := by
  unfold Packed.checkText at check
  exact Witness.sound _ check

end Sigma4
