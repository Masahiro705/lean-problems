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

For the Euler product P over primes through m³, compare P with H(m⁶).
Each integer missed by P has a prime divisor in (m³, m⁴], (m⁴, m⁵]
or (m⁵, m⁶]. These three intervals give an upper bound on the missed
harmonic mass. The prime harmonic limit then implies P ≥ 3/2 log(m³)
for sufficiently large m.

To pass to the prime sum, combine the Euler factors at 2 and 3 into 3.
At the other primes, log y ≤ sinh(log y) bounds the error beyond 1/p
by 1/(2p(p−1)). Sum this bound over primes through 30, then telescope
over all remaining integers. This costs at most 1/3, leaving the lower
bound log(3/2) − 1/3 > 7/100 for M.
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

private theorem smooth_sum_le_euler (n : ℕ) (s : Finset ℕ)
    (hs : ∀ k ∈ s, k ∈ (n+1).smoothNumbers) :
    ∑ k ∈ s, (k : ℝ)⁻¹ ≤ ∏ p ∈ n.primesLE, (1 - (p : ℝ)⁻¹)⁻¹ := by
  let embed : ↥s → (n+1).smoothNumbers := fun x => ⟨x.1, hs x.1 x.2⟩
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

private def multiples (a b r : ℕ) : Finset ℕ :=
  ((b.primesLE \ a.primesLE) ×ˢ Finset.Icc 1 r).image fun z => z.1 * z.2

private theorem mem_multiples {k p a b r : ℕ} (hp : p.Prime) (hd : p ∣ k)
    (hk : 1 ≤ k) (ha : a < p) (hb : p ≤ b) (hr : k ≤ a * r) :
    k ∈ multiples a b r := by
  have hpk := Nat.le_of_dvd hk hd
  exact Finset.mem_image.mpr ⟨(p, k/p), Finset.mem_product.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hb, hp⟩,
      fun h => ha.not_ge (Nat.mem_primesLE.mp h).1⟩, Finset.mem_Icc.mpr
      ⟨Nat.div_pos hpk hp.pos, Nat.div_le_of_le_mul (hr.trans (Nat.mul_le_mul_right _ ha.le))⟩⟩,
    Nat.mul_div_cancel' hd⟩

private theorem sum_multiples {a b r : ℕ} (hab : a ≤ b) :
    ∑ k ∈ multiples a b r, (k : ℝ)⁻¹ ≤
      (primeHarmonic b - primeHarmonic a) * (harmonic r : ℝ) := by
  unfold multiples primeHarmonic
  refine (Finset.sum_image_le_of_nonneg (fun x _ => by positivity)).trans_eq ?_
  rw [Finset.sum_product, ← Finset.sum_sdiff_eq_sub (Nat.primesLE_mono hab),
    harmonic_eq_sum_Icc, Rat.cast_sum, Finset.sum_mul_sum]
  simp [mul_comm]

private theorem union_sum (A B : Finset ℕ) :
    ∑ k ∈ A ∪ B, (k : ℝ)⁻¹ ≤ (∑ k ∈ A, (k : ℝ)⁻¹) + ∑ k ∈ B, (k : ℝ)⁻¹ := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => by positivity))

private theorem harmonic_cover {m : ℕ} (hm : 1 ≤ m) :
    6 * Real.log m ≤ (∏ p ∈ (m^3).primesLE, (1 - (p : ℝ)⁻¹)⁻¹) +
      (primeHarmonic (m^4) - primeHarmonic (m^3)) * (harmonic (m^3) : ℝ) +
      (primeHarmonic (m^5) - primeHarmonic (m^4)) * (harmonic (m^2) : ℝ) +
      (primeHarmonic (m^6) - primeHarmonic (m^5)) * (harmonic m : ℝ) := by
  classical
  let S := (Finset.Icc 1 (m^6)).filter (· ∈ (m^3+1).smoothNumbers)
  let A := multiples (m^3) (m^4) (m^3)
  let B := multiples (m^4) (m^5) (m^2)
  let C := multiples (m^5) (m^6) m
  have hcover : Finset.Icc 1 (m^6) ⊆ S ∪ A ∪ B ∪ C := by
    intro k hk
    simp only [Finset.mem_union]
    by_cases hs : k ∈ (m^3+1).smoothNumbers
    · exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hk, hs⟩)))
    rw [Nat.mem_smoothNumbers'] at hs
    push Not at hs
    obtain ⟨p, hp, hd, hp3⟩ := hs
    obtain ⟨h1, h6⟩ := Finset.mem_Icc.mp hk
    by_cases hp4 : p ≤ m^4
    · exact Or.inl (Or.inl (Or.inr (mem_multiples hp hd h1 hp3 hp4
        (h6.trans_eq (by ring)))))
    by_cases hp5 : p ≤ m^5
    · exact Or.inl (Or.inr (mem_multiples hp hd h1 (lt_of_not_ge hp4) hp5
        (h6.trans_eq (by ring))))
    exact Or.inr (mem_multiples hp hd h1 (lt_of_not_ge hp5)
      ((Nat.le_of_dvd h1 hd).trans h6) (h6.trans_eq (by ring)))
  have hh : Real.log ((m^6 : ℕ) : ℝ) ≤ (harmonic (m^6) : ℝ) := by
    simpa only [Nat.floor_natCast] using log_le_harmonic_floor ((m^6 : ℕ) : ℝ) (by positivity)
  rw [Nat.cast_pow, Real.log_pow, harmonic_eq_sum_Icc, Rat.cast_sum] at hh
  simp only [Rat.cast_inv, Rat.cast_natCast, Nat.cast_ofNat] at hh
  refine hh.trans ((Finset.sum_le_sum_of_subset_of_nonneg hcover
    (fun _ _ _ => by positivity)).trans ?_)
  refine (union_sum _ _).trans (add_le_add ?_ (sum_multiples (Nat.pow_le_pow_right hm (by decide))))
  refine (union_sum _ _).trans (add_le_add ?_ (sum_multiples (Nat.pow_le_pow_right hm (by decide))))
  refine (union_sum _ _).trans (add_le_add ?_ (sum_multiples (Nat.pow_le_pow_right hm (by decide))))
  exact smooth_sum_le_euler _ _ (fun _ hk => (Finset.mem_filter.mp hk).2)

private theorem power_limit (k : ℕ) (hk : k ≠ 0) :
    Tendsto (fun m : ℕ => primeHarmonic (m ^ k) - Real.log (Real.log m))
      atTop (𝓝 (Mertens.M + Real.log k)) := by
  have h : Tendsto (fun n : ℕ => primeHarmonic n - Real.log (Real.log (n : ℝ)))
      atTop (𝓝 Mertens.M) := meisselMertensConstant
  apply ((h.comp (tendsto_pow_atTop hk)).add_const (Real.log k)).congr'
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm' := Real.log_pos (show (1 : ℝ) < m by exact_mod_cast hm)
  simp only [Function.comp_apply, Nat.cast_pow, Real.log_pow,
    Real.log_mul (show (k : ℝ) ≠ 0 by positivity) hm'.ne']
  ring

private theorem interval_loss {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) {q : ℝ}
    (hq : 0 ≤ q) (hlog : Real.log b - Real.log a < q) :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ,
      (primeHarmonic (m^b) - primeHarmonic (m^a)) * (harmonic r : ℝ) ≤
      q * (1 + Real.log r) := by
  have h := ((power_limit b hb).sub (power_limit a ha)).eventually_lt_const
    (show Mertens.M + Real.log b - (Mertens.M + Real.log a) < q by linarith)
  filter_upwards [h] with m hm r
  refine mul_le_mul (by linarith) (harmonic_le_one_add_log r) ?_ hq
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  exact Finset.sum_nonneg (fun _ _ => by positivity)

private theorem euler_eventually_ge :
    ∀ᶠ m : ℕ in atTop, 3 / 2 * Real.log ((m^3 : ℕ) : ℝ) ≤
      ∏ p ∈ (m^3).primesLE, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h34 := interval_loss (a := 3) (b := 4) (q := 288/1000) (by decide) (by decide)
    (by norm_num) (by norm_num; linarith [Real.log_two_lt_d9, Real.log_three_gt_d9])
  have h45 := interval_loss (a := 4) (b := 5) (q := 224/1000) (by decide) (by decide)
    (by norm_num) (by norm_num; linarith [Real.log_five_lt_d9, Real.log_two_gt_d9])
  have h56 := interval_loss (a := 5) (b := 6) (q := 183/1000) (by decide) (by decide)
    (by norm_num) (by norm_num; linarith [Real.log_two_lt_d9, Real.log_three_lt_d9,
      Real.log_five_gt_d9])
  have hlog : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h34, h45, h56, hlog.eventually (eventually_ge_atTop 200),
    eventually_ge_atTop 1] with m hA hB hC hL hm
  specialize hA (m^3)
  specialize hB (m^2)
  specialize hC m
  simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hA hB ⊢
  linarith only [harmonic_cover hm, hA, hB, hC, hL]

/-- A positive lower bound for the shift in Erdős #796. -/
theorem seven_hundredths_le_mertensM : (7 : ℝ) / 100 ≤ Mertens.M := by
  have h : Tendsto (fun n : ℕ => primeHarmonic n - Real.log (Real.log (n : ℝ)))
      atTop (𝓝 Mertens.M) := meisselMertensConstant
  apply ge_of_tendsto (h.comp (tendsto_pow_atTop (by decide : 3 ≠ 0)))
  filter_upwards [euler_eventually_ge, eventually_ge_atTop 4] with m he hm
  let n := m^3
  have hn : 30 ≤ n := le_trans (by decide : 30 ≤ 4^3) (Nat.pow_le_pow_left hm _)
  have hpos := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast (show 1 < n by omega))
  have H : Real.log (3 / 2 * Real.log n) ≤
      Real.log (∏ p ∈ n.primesLE, (1 - (p : ℝ)⁻¹)⁻¹) :=
    Real.log_le_log (by positivity) he
  have hp : ∀ p ∈ n.primesLE, (1 - (p : ℝ)⁻¹)⁻¹ ≠ 0 := by
    intro p hpn
    have h₁ : (1 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hpn).2.one_lt
    exact (inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ h₁))).ne'
  rw [Real.log_prod hp, Real.log_mul (by norm_num) hpos.ne',
    Real.log_div (by norm_num) (by norm_num)] at H
  change 7 / 100 ≤ (∑ p ∈ n.primesLE, (p : ℝ)⁻¹) - Real.log (Real.log n)
  linarith only [H.trans (log_euler_le n hn), Real.log_three_gt_d9, Real.log_two_lt_d9,
    show 0 ≤ (n : ℝ)⁻¹ by positivity]

end Erdos796
