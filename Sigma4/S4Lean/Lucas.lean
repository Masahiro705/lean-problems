import S4Lean.LucasTest
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.List.Prime

/-! Soundness of the indexed Lucas certificates. Every candidate inherits
the primality of its listed factors by induction on the row number. -/

namespace Sigma4.PrimeTable

theorem residue_eq (m a e : ℕ) : residue m a e = a ^ e % m := by
  induction e using Nat.strongRecOn generalizing a with
  | ind e ih =>
    rw [residue]
    split
    · subst e; rw [pow_zero]
    · rename_i h
      have step := ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)) (a * a % m)
      rw [← Nat.pow_mod, ← sq, ← pow_mul, sq a] at step
      simp only [step, Nat.mod_mul_mod]
      split
      · rw [show 2 * (e / 2) = e by omega]
      · rw [← pow_succ, show 2 * (e / 2) + 1 = e by omega]

private theorem one_iff {m : ℕ} (hm : 1 < m) (a e : ℕ) :
    residue m a e = 1 ↔ (a : ZMod m) ^ e = 1 := by
  simpa only [residue_eq, Nat.cast_pow, Nat.cast_one, Nat.ModEq, Nat.mod_eq_of_lt hm] using
    (ZMod.natCast_eq_natCast_iff (a ^ e) 1 m).symm

theorem sound (t : PrimeTable) (ok : t.check = true) :
    ∀ i < t.size, Nat.Prime (t.p i) := by
  simp only [check, List.all_eq_true, List.mem_range, rowOK, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne] at ok
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    obtain ⟨⟨⟨⟨hm, earlier⟩, prod⟩, full⟩, partials⟩ := ok i hi
    have factors : ∀ q ∈ (t.deps i).map t.p, Prime q := by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      have hj' := earlier j hj
      exact (ih j hj' (hj'.trans hi)).prime
    refine lucas_primality _ (t.a i : ZMod (t.p i)) ((one_iff hm _ _).mp full) ?_
    intro q hq hd
    have key := mem_list_primes_of_dvd_prod hq.prime factors (prod.symm ▸ hd)
    exact mt (one_iff hm _ _).mpr (partials q key)

theorem bases (t : PrimeTable) (n : ℕ) (index : ℕ → ℕ)
    (h : t.check = true) (hb : t.checkBases n index = true) :
    (∀ i : Fin n, Nat.Prime (t.p (index i.val))) ∧
      Function.Injective (fun i : Fin n => t.p (index i.val)) := by
  simp only [checkBases, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hb
  have mono : StrictMonoOn (fun k => t.p (index k)) (Set.Iio n) :=
    strictMonoOn_of_lt_succ Set.ordConnected_Iio fun i _ hi hj => (hb i hi).2 hj
  exact ⟨fun i => t.sound h _ (hb i i.isLt).1,
    fun i j eq => Fin.ext (mono.injOn i.isLt j.isLt eq)⟩

end Sigma4.PrimeTable
