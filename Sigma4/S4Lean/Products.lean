import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Squarefree

/-!
# From incidence counts to divisor sums

The two enumerations of slots record the same factors, with repetitions.
Only the input bases need to be prime. The labels on the output side may
even repeat, since equality of all the counts is sufficient.
-/

namespace Sigma4
open Finset ArithmeticFunction

/-- The backward indices certify injectivity on slots. Matching total
sizes converts this into a permutation, so products can be regrouped. -/
theorem sparse_collision {I Q : Type*} [Fintype I] [Fintype Q]
    (p : I → ℕ) (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (q : Q → ℕ) (d : Q → ℕ) (row : ∀ j, Fin (d j) → I)
    (w : I → ℕ) (fw : (Σ i, Fin (w i)) → (Σ j, Fin (d j)))
    (back : ∀ j, Fin (d j) → ℕ) (hs : (∑ i, w i) = ∑ j, d j)
    (hrow : ∀ i, p i ^ 4 + 1 = ∏ k, q (fw ⟨i,k⟩).1)
    (hmatch : ∀ i k, row (fw ⟨i,k⟩).1 (fw ⟨i,k⟩).2 = i ∧
        back (fw ⟨i,k⟩).1 (fw ⟨i,k⟩).2 = k.val)
    (x y : I → Bool) (hne : x ≠ y)
    (heq : ∀ j, (∑ k, if x (row j k) then 1 else 0 : ℕ) =
       ∑ k, if y (row j k) then 1 else 0) :
    ¬ Function.Injective (fun n : ℕ+ => ArithmeticFunction.sigma 4 (n : ℕ)) := by
  intro inj
  have perm : Function.Bijective fw := by
    rw [Fintype.bijective_iff_injective_and_card, Fintype.card_sigma, Fintype.card_sigma]
    refine ⟨?_, by simpa using hs⟩
    rintro ⟨i,k⟩ ⟨j,l⟩ e
    have a := hmatch i k
    rw [e, (hmatch j l).1, (hmatch j l).2] at a
    obtain ⟨rfl, h⟩ := a
    rw [Fin.ext h]
  let S (z : I → Bool) := univ.filter fun i => z i
  let N (z : I → Bool) : ℕ+ := ⟨∏ i ∈ S z, p i, prod_pos fun i _ => (hp i).pos⟩
  have readback (z : I → Bool) : (N z : ℕ).primeFactors = (S z).image p := by
    have prime : ∀ a ∈ (S z).image p, Nat.Prime a := by
      rintro _ ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      exact hp i
    simpa [prod_image hinj.injOn, N] using Nat.primeFactors_prod prime
  have eval (z : I → Bool) : ArithmeticFunction.sigma 4 (N z : ℕ) =
      ∏ j, q j ^ (∑ k, if z (row j k) then 1 else 0 : ℕ) := by
    have shuffle := Fintype.prod_bijective fw perm
      (fun t => if z t.1 then q (fw t).1 else 1)
      (fun t => if z (row t.1 t.2) then q t.1 else 1)
      (fun ⟨i,k⟩ => by simp only [(hmatch i k).1])
    rw [Fintype.prod_sigma, Fintype.prod_sigma] at shuffle
    refine Eq.trans ?_ (shuffle.trans ?_)
    · change ArithmeticFunction.sigma 4 (∏ i ∈ S z, p i) = _
      unfold S
      rw [isMultiplicative_sigma.map_prod, prod_filter]
      · refine Fintype.prod_congr _ _ fun i => ?_
        have h := sigma_apply_prime_pow (k := 4) (i := 1) (hp i)
        simp [sum_range_succ] at h
        rw [Nat.add_comm, hrow i] at h
        cases hz : z i <;> simp [hz, h]
      · exact fun i _ j _ ne => (Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne ne)
    · refine Fintype.prod_congr _ _ fun j => ?_
      rw [← prod_pow_eq_pow_sum]
      exact Fintype.prod_congr _ _ fun k => by split <;> simp
  have e : N x = N y := inj (by simp only [eval, heq])
  have f := image_injective hinj ((readback x).symm.trans (e ▸ readback y))
  apply hne
  funext i
  rw [Bool.eq_iff_iff]
  simpa [S] using (show i ∈ S x ↔ i ∈ S y by rw [f])

end Sigma4
