module

public import Erdos796.MeisselMertensProof
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-!
# A lower bound for the Meissel–Mertens constant

The Euler product over primes through n contains the harmonic sum. Bound
the first two log factors together by log 3. At the other primes use
log y ≤ sinh(log y) to bound the error beyond 1/p by 1/(2p(p−1)).
We handle the primes through 30 exactly in this bound and telescope over
all remaining integers. The limiting estimate needs no numerical oracle.
-/

namespace Erdos796
open Filter Topology

private noncomputable def invNat : ℕ →* ℝ where
  toFun a := (a : ℝ)⁻¹
  map_one' := by simp
  map_mul' := by intro a b; simp [mul_comm]

private theorem invNat_prime {p : ℕ} (hp : p.Prime) : ‖invNat p‖ < 1 := by
  change ‖(p : ℝ)⁻¹‖ < 1
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

private theorem log_le_euler (n : ℕ) :
    Real.log n ≤ ∏ p ∈ n.primesLE, (1 - (p : ℝ)⁻¹)⁻¹ := by
  let s := Finset.Icc 1 n
  let embed : ↥s → (n+1).smoothNumbers := fun x =>
    ⟨x.1, Nat.mem_smoothNumbers_of_lt (Finset.mem_Icc.mp x.2).1
      (Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2)⟩
  have inj : Function.Injective embed := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : (n+1).smoothNumbers => z.val) h)
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := invNat) invNat_prime (n+1)).2
  have hpos (m : (n+1).smoothNumbers) : 0 ≤ invNat m := by
    change 0 ≤ (m.val : ℝ)⁻¹
    positivity
  have hm := hs.summable.sum_le_tsum (s.attach.image embed) (fun m _ => hpos m)
  rw [hs.tsum_eq, Finset.sum_image inj.injOn] at hm
  have hh : Real.log n ≤ (harmonic n : ℝ) := by
    simpa only [Nat.floor_natCast] using log_le_harmonic_floor (n : ℝ) (by positivity)
  refine hh.trans ?_
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast]
  rw [← Finset.sum_attach]
  exact hm

private theorem log_factor_bound {p : ℝ} (hp : 1 < p) :
    Real.log (1 - p⁻¹)⁻¹ ≤ p⁻¹ + ((p - 1)⁻¹ - p⁻¹) / 2 := by
  have hx : 0 < 1 - p⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  have hx' : 1 ≤ (1 - p⁻¹)⁻¹ := by
    rw [one_le_inv₀ hx]
    exact sub_le_self _ (by positivity)
  have hh := Real.self_le_sinh_iff.mpr (Real.log_nonneg hx')
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by positivity), inv_inv] at hh
  refine hh.trans_eq ?_
  have : 0 < p - 1 := by linarith
  field_simp
  ring

private theorem log_euler_le (n : ℕ) (hn : 30 ≤ n) :
    ∑ p ∈ n.primesLE, Real.log (1 - (p : ℝ)⁻¹)⁻¹ ≤
      (∑ p ∈ n.primesLE, (p : ℝ)⁻¹) + (1 / 3 - (n : ℝ)⁻¹ / 2) := by
  induction n, hn using Nat.le_induction with
  | base =>
    let S : Finset ℕ := {5, 7, 11, 13, 17, 19, 23, 29}
    have hS : Nat.primesLE 30 = insert 2 (insert 3 S) := by unfold S; decide +kernel
    have hrest : (∑ p ∈ S, Real.log (1 - (p : ℝ)⁻¹)⁻¹) ≤
        ∑ p ∈ S, ((p : ℝ)⁻¹ + (((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹) / 2) := by
      apply Finset.sum_le_sum
      intro p hp
      have hmem : p ∈ Nat.primesLE 30 := by rw [hS]; simp [hp]
      exact log_factor_bound (by exact_mod_cast (Nat.mem_primesLE.mp hmem).2.one_lt)
    have hlog : Real.log (1 - (2 : ℝ)⁻¹)⁻¹ + Real.log (1 - (3 : ℝ)⁻¹)⁻¹ =
        Real.log 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [hS, Finset.sum_insert (by simp [S]), Finset.sum_insert (by simp [S]),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), ← add_assoc,
      Nat.cast_ofNat, Nat.cast_ofNat, hlog]
    refine (add_le_add (Real.log_three_lt_d9.le) hrest).trans ?_
    norm_num [S]
  | succ n hn ih =>
    have hn' : (1 : ℝ) < ((n+1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < n+1 by omega)
    rw [Nat.primesLE_succ]
    split
    · have hh : n+1 ∉ n.primesLE := by simp [Nat.mem_primesLE]
      rw [Finset.sum_insert hh, Finset.sum_insert hh]
      have ht := log_factor_bound hn'
      rw [show ((n+1 : ℕ) : ℝ) - 1 = (n : ℝ) by push_cast; ring] at ht
      linarith
    · have hle : (↑(n+1) : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ := by
        gcongr
        omega
      linarith

/-- Finite bound on the prime harmonic sum, valid for every n ≥ 30. -/
theorem log_log_le_primeHarmonic_add_third {n : ℕ} (hn : 30 ≤ n) :
    Real.log (Real.log n) ≤ (∑ p ∈ n.primesLE, (p : ℝ)⁻¹) + 1 / 3 := by
  have h := Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < n by omega))) (log_le_euler n)
  have hp : ∀ p ∈ n.primesLE, (1 - (p : ℝ)⁻¹)⁻¹ ≠ 0 := by
    intro p hpn
    have h₁ : (1 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hpn).2.one_lt
    exact (inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ h₁))).ne'
  rw [Real.log_prod hp] at h
  refine (h.trans (log_euler_le n hn)).trans ?_
  linarith [show 0 ≤ (n : ℝ)⁻¹ by positivity]

/-- An absolute lower endpoint for the shift in Erdős #796. -/
theorem neg_third_le_mertensM : -(1 : ℝ) / 3 ≤ Mertens.M := by
  have h : Tendsto (fun n : ℕ => primeHarmonic n - Real.log (Real.log (n : ℝ)))
      atTop (𝓝 Mertens.M) := meisselMertensConstant
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop 30] with n hn
  unfold primeHarmonic
  linarith [log_log_le_primeHarmonic_add_third hn]

end Erdos796
