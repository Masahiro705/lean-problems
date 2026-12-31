import Jyoya.SixPoly
import Jyoya.SixCount
import Mathlib.Tactic.Choose

/-!
# Problem 6. The sum of root-square sums

The solutions are counted as polynomials without repetitions. Inside each
polynomial the roots are counted with their exact algebraic multiplicities.
-/

namespace Jyoya.Problem6

open Polynomial

set_option autoImplicit false

/-- The sum of squares of all complex roots, with multiplicities. -/
noncomputable def S (p : ℂ[X]) : ℂ := (p.roots.map fun a => a ^ 2).sum

/-- Any enumeration of the root multiset gives the same statistic. -/
theorem S_eq_sum {n : ℕ} {p : ℂ[X]} {a : Fin n → ℂ}
    (ha : p.roots = Finset.univ.val.map a) : S p = ∑ i, a i ^ 2 := by
  rw [S, ha, Multiset.map_map]
  rfl

private theorem S_of_solution {n : ℕ} {p : ℂ[X]} (hp : IsSolution n p) :
    S p = p.roots.sum + (n : ℂ) * 2 := by
  obtain ⟨hc, hm⟩ := (polyEquiv n ⟨p, hp⟩).property
  rw [polyEquiv_val] at hc hm
  have h := congrArg Multiset.sum hm
  rw [show f = fun z : ℂ => z ^ 2 - 2 from rfl, Multiset.sum_map_sub,
    Multiset.map_const', Multiset.sum_replicate, hc, nsmul_eq_mul] at h
  exact sub_eq_iff_eq_add.mp h

/-- Transport the finite set of invariant multisets back to actual polynomials. -/
private theorem realize {n : ℕ} (T : Finset (Multiset ℂ))
    (hT : ∀ s, s ∈ T ↔ s.card = n ∧ s.map f = s) :
    ∃ P : Finset ℂ[X], (∀ p, p ∈ P ↔ IsSolution n p) ∧ P.card = T.card ∧
      ∑ p ∈ P, p.roots.sum = ∑ s ∈ T, s.sum := by
  let Q (s : T) := (polyEquiv n).symm ⟨s.val, (hT _).mp s.property⟩
  have hr (s : T) : (Q s).val.roots = s.val := by
    rw [← polyEquiv_val]
    simp [Q]
  let e : T ↪ ℂ[X] := ⟨fun s => (Q s).val, by
    intro s t h
    apply Subtype.ext
    exact (hr s).symm.trans ((congrArg roots h).trans (hr t))⟩
  refine ⟨T.attach.map e, ?_, by rw [Finset.card_map, Finset.card_attach], ?_⟩
  · intro p
    rw [Finset.mem_map]
    constructor
    · rintro ⟨s, _, rfl⟩
      exact (Q s).property
    · intro hp
      let s := polyEquiv n ⟨p, hp⟩
      refine ⟨⟨s.val, (hT _).mpr s.property⟩, Finset.mem_attach _ _, ?_⟩
      exact congrArg Subtype.val ((polyEquiv n).symm_apply_apply ⟨p, hp⟩)
  · rw [Finset.sum_map, ← Finset.sum_attach T Multiset.sum]
    exact Finset.sum_congr rfl fun s _ => congrArg Multiset.sum (hr s)

/-- All n-th degree solutions, their number, and the requested total. -/
theorem solution (n : ℕ) (hn : 0 < n) :
    ∃ P : Finset ℂ[X], (∀ p, p ∈ P ↔ IsSolution n p) ∧ P.card = 2 ^ n ∧
      ∑ p ∈ P, S p = (4 * (n : ℂ) + 1) * 2 ^ (n - 1) := by
  choose F hF hc hs using fun i : ℕ => fixed (i + 1) (Nat.succ_pos i)
  obtain ⟨T, hT, ht, hw⟩ := count_invariants f F hF hc n
  obtain ⟨P, hP, hp, hr⟩ := realize T hT
  have hsum : ∑ s ∈ T, s.sum = (2 : ℂ) ^ (n - 1) := by
    have h := hw (fun a => a)
    simp only [Multiset.map_id', hs, Nat.add_eq_right, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_range, hn, if_true] at h
    exact h
  refine ⟨P, hP, hp.trans ht, ?_⟩
  calc
    ∑ p ∈ P, S p = ∑ p ∈ P, (p.roots.sum + (n : ℂ) * 2) :=
      Finset.sum_congr rfl fun p h => S_of_solution ((hP p).mp h)
    _ = _ := by
      rw [Finset.sum_add_distrib, hr, hsum, Finset.sum_const, hp, ht,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [Nat.succ_sub_one, pow_succ]
      ring

end Jyoya.Problem6
