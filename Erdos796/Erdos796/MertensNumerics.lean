module

public import Erdos796.MertensNumericalCertificate
public import Mathlib.Tactic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
namespace Erdos796.MertensNumerics

open Finset Real Filter Topology
open scoped BigOperators

def scale : ℕ := MertensNumericalCertificate.S

def roundUp (a b : ℕ) : ℕ := MertensNumericalCertificate.ceilDiv a b

def hLower (n : ℕ) : ℕ := ∑ i ∈ range n, scale/(i+1)

def hUpper (n : ℕ) : ℕ := ∑ i ∈ range n, roundUp scale (i+1)

def pSet (P : ℕ) : Finset ℕ := P.primesLE

def corrLower (P K : ℕ) : ℕ :=
  ∑ p ∈ pSet P, ∑ k ∈ range (K-1), scale/((k+2)*p^(k+2))

def corrUpper (P K : ℕ) : ℕ :=
  (∑ p ∈ pSet P, ((∑ k ∈ range (K-1), roundUp scale ((k+2)*p^(k+2))) +
      roundUp scale ((K+1)*p^K*(p-1)))) + roundUp scale (2*P)

private theorem range_eval (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range n, f i) = (List.range n).foldl (fun acc i => acc + f i) 0 := by
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range, List.sum_eq_foldl_nat, List.foldl_map]

def boundedPrimeTest (p : ℕ) : Bool := MertensNumericalCertificate.boundedPrimeTest p

private theorem boundedPrimeTest_iff {p : ℕ} (hP : p ≤ 2048) :
    boundedPrimeTest p = true ↔ p.Prime := by
  simp only [boundedPrimeTest, MertensNumericalCertificate.boundedPrimeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hp2, h⟩
    by_contra hnp
    have hm2 := (Nat.minFac_prime (show p ≠ 1 by omega)).two_le
    have hmlt := (Nat.not_prime_iff_minFac_lt hp2).mp hnp
    have hs := Nat.minFac_sq_le_self (show 0 < p by omega) hnp
    have hm45 : p.minFac ≤ 45 := by
      by_contra! hh
      nlinarith
    have hh := h (p.minFac-2) (by omega)
    rw [Nat.sub_add_cancel hm2] at hh
    rcases hh with hh|hh
    · omega
    · exact hh (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd _))
  · intro hp
    refine ⟨hp.two_le, fun k hk => ?_⟩
    by_cases hkp : p ≤ k+2
    · exact Or.inl hkp
    · exact Or.inr (fun h => (Nat.prime_def_lt'.mp hp).2 (k+2) (by omega)
        (by omega) (Nat.dvd_of_mod_eq_zero h))

private def boundedPrimes : List ℕ := MertensNumericalCertificate.primes

private theorem pSet2048_eq : pSet 2048 = boundedPrimes.toFinset := by
  ext p
  simp only [pSet, Nat.mem_primesLE, boundedPrimes, MertensNumericalCertificate.primes, List.mem_toFinset, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hp,hpr⟩
    exact ⟨by omega, (boundedPrimeTest_iff hp).mpr hpr⟩
  · rintro ⟨hp,hpr⟩
    exact ⟨by omega, (boundedPrimeTest_iff (by omega)).mp hpr⟩

private theorem boundedPrimes_nodup : boundedPrimes.Nodup := by
  exact List.nodup_range.filter _

private theorem pSet_eval (f : ℕ → ℕ) :
    (∑ p ∈ pSet 2048, f p) = boundedPrimes.foldl (fun acc i => acc + f i) 0 := by
  rw [pSet2048_eq, List.sum_toFinset _ boundedPrimes_nodup, List.sum_eq_foldl_nat, List.foldl_map]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 300000 in
theorem hLower4096 : hLower 4096 = 8895103896964326 := by
  rw [hLower, range_eval]
  exact MertensNumericalCertificate.harmonic_floor

set_option maxRecDepth 100000 in
set_option maxHeartbeats 300000 in
theorem hUpper4096 : hUpper 4096 = 8895103896968381 := by
  rw [hUpper, range_eval]
  exact MertensNumericalCertificate.harmonic_ceil

set_option maxRecDepth 100000 in
set_option maxHeartbeats 300000 in
theorem corrLower2048 : corrLower 2048 20 = 315689981221759 := by
  simp only [corrLower, range_eval, pSet_eval]
  exact MertensNumericalCertificate.corr_floor

private theorem corrUpper_eval (K : ℕ) :
    corrUpper 2048 K = MertensNumericalCertificate.correctionCeilFor K := by
  unfold corrUpper MertensNumericalCertificate.correctionCeilFor
    MertensNumericalCertificate.correctionCeilBaseFor
  rw [pSet_eval]
  simp_rw [range_eval]
  rfl

theorem corrUpper2048 : corrUpper 2048 20 = 315934167272819 := by
  exact (corrUpper_eval 20).trans MertensNumericalCertificate.corr_ceil

private theorem scale_pos : 0 < (scale : ℝ) := by norm_num [scale, MertensNumericalCertificate.S]

theorem floor_le_scaled (b : ℕ) (hb : 0 < b) :
    ((scale / b : ℕ) : ℝ) / scale ≤ (1 : ℝ) / b := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  apply (div_le_div_iff₀ scale_pos hb').2
  simpa using (show ((scale/b : ℕ) : ℝ) * (b : ℝ) ≤ scale by exact_mod_cast Nat.div_mul_le_self scale b)

theorem scaled_le_ceil (b : ℕ) (hb : 0 < b) :
    (1 : ℝ) / b ≤ (roundUp scale b : ℝ) / scale := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hmod := Nat.mod_lt (scale+b-1) hb
  have hdiv := Nat.mod_add_div (scale+b-1) b
  have h : scale ≤ roundUp scale b * b := by
    unfold roundUp MertensNumericalCertificate.ceilDiv
    rw [Nat.mul_comm]
    omega
  apply (div_le_div_iff₀ hb' scale_pos).2
  simpa [mul_comm] using (show (scale : ℝ) ≤ (roundUp scale b : ℝ) * b by exact_mod_cast h)

theorem harmonic_bounds (n : ℕ) :
    (hLower n : ℝ) / scale ≤ (harmonic n : ℝ) ∧
    (harmonic n : ℝ) ≤ (hUpper n : ℝ) / scale := by
  unfold hLower hUpper harmonic
  push_cast
  rw [sum_div, sum_div]
  constructor
  · apply sum_le_sum
    intro i hi
    simpa [one_div] using floor_le_scaled (i+1) (by omega)
  · apply sum_le_sum
    intro i hi
    simpa [one_div] using scaled_le_ceil (i+1) (by omega)

theorem gamma_bounds : (577093586 : ℝ)/10^9 < eulerMascheroniConstant ∧
    eulerMascheroniConstant < (577337734 : ℝ)/10^9 := by
  have h := harmonic_bounds 4096
  rw [hLower4096, hUpper4096] at h
  have hlo := eulerMascheroniSeq_lt_eulerMascheroniConstant 4096
  have hup := eulerMascheroniConstant_lt_eulerMascheroniSeq' 4096
  have hlog : log (4096 : ℝ) = 12 * log 2 := by
    rw [show (4096 : ℝ) = 2^12 by norm_num, log_pow]
    norm_num
  have hlog' : log (4097 : ℝ) ≤ 12 * log 2 + 1/4096 := by
    have h₁ := log_le_sub_one_of_pos (show 0 < (4097 : ℝ)/4096 by norm_num)
    rw [log_div (by norm_num) (by norm_num), hlog] at h₁
    linarith
  simp only [eulerMascheroniSeq, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hlo
  rw [show (4096:ℝ)+1=4097 by norm_num] at hlo
  simp only [eulerMascheroniSeq', show (4096:ℕ) ≠ 0 by decide, ite_false, Nat.cast_ofNat] at hup
  generalize hH : (harmonic 4096:ℝ) = H at h hlo hup
  norm_num [scale, MertensNumericalCertificate.S] at h
  rw [hlog] at hup
  constructor <;> linarith [h.1, h.2, log_two_gt_d9, log_two_lt_d9]

/-- The correction to the first term in the logarithmic Euler factor. -/
noncomputable def correction (p : ℕ) : ℝ :=
  if p.Prime then -log (1 - 1/(p:ℝ)) - 1/(p:ℝ) else 0

noncomputable def term (p k : ℕ) : ℝ :=
  1 / (((k+2:ℕ):ℝ) * (p:ℝ)^(k+2))

theorem term_nonneg (p k : ℕ) : 0 ≤ term p k := by unfold term; positivity

private theorem series (p : ℕ) (hp : 2 ≤ p) :
    HasSum (term p) (-log (1 - 1/(p:ℝ)) - 1/(p:ℝ)) := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hx : |(1:ℝ)/p| < 1 := by
    rw [abs_of_nonneg (by positivity), div_lt_one (by positivity)]
    linarith
  have h := hasSum_pow_div_log_of_abs_lt_one hx
  have hs := (summable_nat_add_iff 1).mpr h.summable
  have heq : (fun n : ℕ => ((1:ℝ)/p)^(n+1+1) / (((n+1:ℕ):ℝ)+1)) = term p := by
    funext n
    simp only [term, Nat.cast_add, Nat.cast_one]
    rw [div_pow, one_pow, div_div]
    congr 1
    ring
  have hs' : Summable (term p) := by
    rw [← heq]
    exact hs.congr (fun n => by simp [Function.comp_def, Nat.add_assoc])
  have hsplit := h.summable.sum_add_tsum_nat_add 1
  rw [h.tsum_eq] at hsplit
  simp only [sum_range_one, Nat.zero_add, pow_one, Nat.cast_zero, zero_add, div_one] at hsplit
  have hh : (∑' n : ℕ, ((1:ℝ)/p)^(n+1+1) / (((n+1:ℕ):ℝ)+1)) = ∑' n, term p n := by
    rw [heq]
  have he : (∑' n, term p n) = -log (1 - 1/(p:ℝ)) - 1/(p:ℝ) := by
    rw [← hh]
    have h' : (1:ℝ)/p + (∑' n : ℕ, ((1:ℝ)/p)^(n+1+1) / (((n+1:ℕ):ℝ)+1)) =
      -log (1 - 1/(p:ℝ)) := by simpa [Nat.add_assoc, Nat.cast_add, Nat.cast_one] using hsplit
    linarith
  rw [← he]
  exact hs'.hasSum

theorem correction_eq_prime_power_series {p : ℕ} (hp : p.Prime) :
    correction p = ∑' k, term p k := by
  rw [correction, ite_eq_left hp, (series p hp.two_le).tsum_eq]

noncomputable def remainder (p j : ℕ) : ℝ :=
  1 / (((j+2:ℕ):ℝ) * (p:ℝ)^(j+1) * ((p:ℝ)-1))

theorem tail_le (p j : ℕ) (hp : 2 ≤ p) :
    (∑' k : ℕ, term p (k+j)) ≤ remainder p j := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have hz : (1:ℝ)/p < 1 := by rw [div_lt_one hp0]; linarith
  have hgeo := summable_geometric_of_lt_one (show 0 ≤ (1:ℝ)/p by positivity) hz
  let c : ℝ := 1 / (((j+2:ℕ):ℝ) * (p:ℝ)^(j+2))
  have hc : 0 ≤ c := by positivity
  have hs := (summable_nat_add_iff j).mpr (series p hp).summable
  calc
    (∑' k : ℕ, term p (k+j)) ≤ ∑' k : ℕ, c * ((1:ℝ)/p)^k := by
      apply hs.tsum_le_tsum _ (hgeo.mul_left c)
      intro k
      unfold term c
      rw [show k+j+2 = j+2+k by omega, pow_add, div_pow, one_pow]
      have h : ((j+2:ℕ):ℝ) ≤ ((j+2+k:ℕ):ℝ) := by exact_mod_cast (show j+2 ≤ j+2+k by omega)
      rw [show (1 / (((j+2:ℕ):ℝ) * (p:ℝ)^(j+2))) * (1 / (p:ℝ)^k) =
          1 / (((j+2:ℕ):ℝ) * ((p:ℝ)^(j+2)*(p:ℝ)^k)) by ring]
      gcongr
    _ = remainder p j := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hz]
      unfold c remainder
      rw [show j+2=j+1+1 by omega, pow_succ]
      field_simp
      <;> ring

theorem factor_bounds {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (∑ k ∈ range j, term p k) ≤ correction p ∧
    correction p ≤ (∑ k ∈ range j, term p k) + remainder p j := by
  have h := series p hp.two_le
  have hsplit := h.summable.sum_add_tsum_nat_add j
  rw [h.tsum_eq] at hsplit
  rw [correction, if_pos hp, ← hsplit]
  exact ⟨le_add_of_nonneg_right (tsum_nonneg (fun k => term_nonneg _ _)),
    add_le_add le_rfl (tail_le p j hp.two_le)⟩

theorem correction_nonneg (p : ℕ) : 0 ≤ correction p := by
  by_cases hp : p.Prime
  · have h := (factor_bounds hp 0).1
    simpa using h
  · simp [correction,hp]

theorem correction_le {p : ℕ} (hp : 2 ≤ p) :
    correction p ≤ 1 / (2*(p:ℝ)*((p:ℝ)-1)) := by
  by_cases hprime : p.Prime
  · simpa [remainder] using (factor_bounds hprime 0).2
  · rw [correction, if_neg hprime]
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
    have hsub : 0 ≤ (p:ℝ)-1 := by linarith
    positivity

private noncomputable def major (P k : ℕ) : ℝ :=
  1 / (2*((P+k+1:ℕ):ℝ)*((P+k:ℕ):ℝ))

private theorem major_hasSum (P : ℕ) (hP : 0 < P) :
    HasSum (major P) (1 / (2*(P:ℝ))) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => by unfold major; positivity) _).2
  have hsum : ∀ n : ℕ, ∑ i ∈ range n, major P i =
      1 / (2*(P:ℝ)) - 1 / (2*((P+n:ℕ):ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      unfold major
      push_cast
      have hP' : 0 < (P:ℝ) := by exact_mod_cast hP
      field_simp
      <;> ring
  simp_rw [hsum]
  have ht : Tendsto (fun n : ℕ => (2:ℝ)*((P+n:ℕ):ℝ)) atTop atTop := by
    push_cast
    exact (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  simpa [one_div] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp ht)

theorem correction_summable : Summable correction := by
  apply (summable_nat_add_iff 2).mp
  apply Summable.of_nonneg_of_le (fun k => correction_nonneg (k+2)) _ (major_hasSum 1 (by decide)).summable
  intro k
  have h := correction_le (p:=k+2) (by omega)
  unfold major
  convert h using 1 <;> push_cast <;> ring

theorem correction_tail (P : ℕ) (hP : 0 < P) :
    (∑' k : ℕ, correction (k+(P+1))) ≤ 1/(2*(P:ℝ)) := by
  rw [← (major_hasSum P hP).tsum_eq]
  apply ((summable_nat_add_iff (P+1)).mpr correction_summable).tsum_le_tsum _
    (major_hasSum P hP).summable
  intro k
  have h := correction_le (p:=k+(P+1)) (by omega)
  unfold major
  convert h using 1 <;> push_cast <;> ring

theorem correction_prefix (P : ℕ) :
    (∑ k ∈ range (P+1), correction k) = ∑ p ∈ pSet P, correction p := by
  unfold pSet
  have h : P.primesLE = (range (P+1)).filter Nat.Prime := by
    ext p
    simp [Nat.mem_primesLE, Nat.lt_succ_iff]
  rw [h, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hp : p.Prime <;> simp [hp, correction]

theorem correction_bounds (P K : ℕ) (hP : 0 < P) (hK : 1 ≤ K) :
    (corrLower P K : ℝ)/scale ≤ ∑' p, correction p ∧
    (∑' p, correction p) ≤ (corrUpper P K : ℝ)/scale := by
  have ht := correction_summable.sum_add_tsum_nat_add (P+1)
  rw [correction_prefix] at ht
  rw [← ht]
  constructor
  · unfold corrLower
    push_cast
    rw [sum_div]
    refine (sum_le_sum (fun p hp => ?_)).trans
      (le_add_of_nonneg_right (tsum_nonneg fun _ => correction_nonneg _))
    have hprime := (Nat.mem_primesLE.mp hp).2
    rw [sum_div]
    refine (sum_le_sum (fun k hk => ?_)).trans (factor_bounds hprime (K-1)).1
    have hp0 := hprime.pos
    simpa [term] using floor_le_scaled ((k+2)*p^(k+2)) (by positivity)
  · unfold corrUpper
    push_cast
    rw [add_div, sum_div]
    refine add_le_add (sum_le_sum (fun p hp => ?_))
      ((correction_tail P hP).trans (by simpa using scaled_le_ceil (2*P) (by positivity)))
    have hprime := (Nat.mem_primesLE.mp hp).2
    have hp0 := hprime.pos
    have hp2 := hprime.two_le
    have hp1 : 0 < p-1 := by omega
    rw [add_div, sum_div]
    refine (factor_bounds hprime (K-1)).2.trans (add_le_add (sum_le_sum (fun k hk => ?_)) ?_)
    · simpa [term] using scaled_le_ceil ((k+2)*p^(k+2)) (by positivity)
    · have h := scaled_le_ceil ((K+1)*p^K*(p-1)) (by positivity)
      unfold remainder
      rw [show K-1+2=K+1 by omega, show K-1+1=K by omega]
      push_cast at h
      simpa [Nat.cast_sub (show 1 ≤ p by omega)] using h

end Erdos796.MertensNumerics
