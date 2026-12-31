module

public import Erdos796.MertensCertified

@[expose] public section
namespace Erdos796.MertensNumerics

open Real Finset

def logTwoApprox (n : ℕ) : ℚ :=
  2 * ∑ i ∈ range n, (1/3:ℚ)^(2*i+1) / ((2*i+1:ℕ):ℚ)

def primeApprox (n : ℕ) : ℚ :=
  ∑ p ∈ pSet n, ∑ k ∈ range n, 1 / (((k+2:ℕ):ℚ)*((p:ℚ)^(k+2)))

def mertensApprox (n : ℕ) : ℚ :=
  harmonic (2^n) - (n:ℚ)*logTwoApprox n - primeApprox n

theorem logTwoApprox_bounds (n : ℕ) :
    (logTwoApprox n : ℝ) ≤ log 2 ∧
    log 2 ≤ (logTwoApprox n : ℝ) + 2*(1/3:ℝ)^(2*n+1)/(1-(1/3:ℝ)^2) := by
  have hl := sum_range_le_log_div (x:=1/3) (by norm_num) (by norm_num) n
  have hu := log_div_le_sum_range_add (x:=1/3) (by norm_num) (by norm_num) n
  norm_num1 at hl hu
  unfold logTwoApprox
  push_cast
  constructor
  · linarith
  · rw [show (1-(1/3:ℝ)^2)=8/9 by norm_num]
    linarith

private theorem nine_pow_ge_sq (n : ℕ) : (n+1)^2 ≤ 9^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    calc
      (n+1+1)^2 ≤ (3*(n+1))^2 := Nat.pow_le_pow_left (by omega) _
      _ = 9*(n+1)^2 := by ring
      _ ≤ 9*9^n := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

private theorem scaled_log_error (n : ℕ) (hn : 0 < n) :
    (n:ℝ)*(log 2 - (logTwoApprox n:ℝ)) ≤ 1/(n:ℝ) := by
  have h := (logTwoApprox_bounds n).2
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hpow : ((n:ℝ)+1)^2 ≤ (9:ℝ)^n := by exact_mod_cast nine_pow_ge_sq n
  have hden : (0:ℝ) < 9^n := by positivity
  have he : 2*(1/3:ℝ)^(2*n+1)/(1-(1/3:ℝ)^2) = 3/(4*9^n) := by
    rw [pow_add, pow_mul]
    norm_num
    ring_nf
    simp [one_div]
  rw [he] at h
  calc
    (n:ℝ)*(log 2 - (logTwoApprox n:ℝ)) ≤ (n:ℝ)*(3/(4*9^n)) := by gcongr; linarith
    _ ≤ 1/(n:ℝ) := by
      apply (le_div_iff₀ hn').2
      field_simp
      nlinarith

theorem primeApprox_bounds (n : ℕ) (hn : 0 < n) :
    (primeApprox n : ℝ) ≤ ∑' p, correction p ∧
    (∑' p, correction p) ≤ (primeApprox n : ℝ) + 1/(2:ℝ)^(n+1) + 1/(2*(n:ℝ)) := by
  unfold primeApprox
  push_cast
  have ht := correction_summable.sum_add_tsum_nat_add (n+1)
  rw [correction_prefix] at ht
  rw [← ht]
  constructor
  · refine (sum_le_sum (fun p hp => ?_)).trans
      (le_add_of_nonneg_right (tsum_nonneg fun _ => correction_nonneg _))
    simpa [term] using (factor_bounds (Nat.mem_primesLE.mp hp).2 n).1
  · have he : ∀ p ∈ pSet n, correction p ≤
        (∑ k ∈ range n, term p k) + 1/(((n+2:ℕ):ℝ)*(2:ℝ)^(n+1)) := by
      intro p hp
      have hp' : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
      refine (factor_bounds (Nat.mem_primesLE.mp hp).2 n).2.trans ?_
      unfold remainder
      apply add_le_add le_rfl
      -- The remaining geometric tail decreases with the prime.
      have hpPow : (2:ℝ)^(n+1) ≤ (p:ℝ)^(n+1) := pow_le_pow_left₀ (by norm_num) hp' _
      have hpSub : 1 ≤ (p:ℝ)-1 := by linarith
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      calc
        ((n+2:ℕ):ℝ)*2^(n+1) ≤ ((n+2:ℕ):ℝ)*(p:ℝ)^(n+1) :=
          mul_le_mul_of_nonneg_left hpPow (by positivity)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hpSub
    have hs := sum_le_sum he
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hs
    have hcard : (pSet n).card ≤ n+1 := by
      calc (pSet n).card ≤ (range (n+1)).card := card_le_card (by
              intro p hp
              exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.mem_primesLE.mp hp).1))
        _ = n+1 := card_range _
    have hN : ((pSet n).card:ℝ) ≤ ((n+2:ℕ):ℝ) := by exact_mod_cast (show (pSet n).card ≤ n+2 by omega)
    have hmul : ((pSet n).card:ℝ)*(1/(((n+2:ℕ):ℝ)*(2:ℝ)^(n+1))) ≤ 1/(2:ℝ)^(n+1) := by
      calc _ ≤ ((n+2:ℕ):ℝ)*(1/(((n+2:ℕ):ℝ)*(2:ℝ)^(n+1))) := by gcongr
        _ = _ := by field_simp
    have htail := correction_tail n hn
    simp only [term, Nat.cast_add, Nat.cast_ofNat] at hs hmul ⊢
    have hs' := hs.trans (add_le_add le_rfl hmul)
    exact (add_le_add hs' htail).trans (by linarith)

theorem mertensApprox_error (n : ℕ) (hn : 0 < n) :
    0 ≤ (mertensApprox n:ℝ)-Mertens.M ∧
    (mertensApprox n:ℝ)-Mertens.M ≤ 4/(n:ℝ) := by
  have hgL := eulerMascheroniSeq_lt_eulerMascheroniConstant (2^n)
  have hgU := eulerMascheroniConstant_lt_eulerMascheroniSeq' (2^n)
  have hN : (0:ℝ) < (2:ℝ)^n := by positivity
  have hpowlog : log ((2:ℝ)^n) = (n:ℝ)*log 2 := log_pow _ _
  have hlogadd : log ((2:ℝ)^n+1) ≤ (n:ℝ)*log 2 + 1/(2:ℝ)^n := by
    have ht := log_le_sub_one_of_pos (x:=((2:ℝ)^n+1)/(2:ℝ)^n) (by positivity)
    rw [log_div (by positivity) hN.ne', hpowlog] at ht
    have he : ((2:ℝ)^n+1)/(2:ℝ)^n - 1 = 1/(2:ℝ)^n := by field_simp; ring
    linarith
  simp only [eulerMascheroniSeq, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hgL
  simp only [eulerMascheroniSeq', pow_ne_zero n (by decide : (2:ℕ) ≠ 0), if_false,
    Nat.cast_pow, Nat.cast_ofNat, hpowlog] at hgU
  have hp := primeApprox_bounds n hn
  have hl := (logTwoApprox_bounds n).1
  have hscaled := scaled_log_error n hn
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hnonneg : 0 ≤ (n:ℝ)*(log 2 - (logTwoApprox n:ℝ)) := mul_nonneg hn'.le (sub_nonneg.mpr hl)
  have h2n : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast n.lt_two_pow_self.le
  have h2n1 : (n:ℝ) ≤ (2:ℝ)^(n+1) := by rw [pow_succ]; nlinarith
  have hr : (1:ℝ)/2^n ≤ 1/(n:ℝ) := one_div_le_one_div_of_le hn' h2n
  have hr1 : (1:ℝ)/2^(n+1) ≤ 1/(n:ℝ) := one_div_le_one_div_of_le hn' h2n1
  have hr2 : (1:ℝ)/(2*(n:ℝ)) ≤ 1/(n:ℝ) := by gcongr; linarith
  rw [Erdos796.mertens_eq_correction]
  unfold mertensApprox
  push_cast
  have hγlow : 0 ≤ (harmonic (2^n):ℝ) - (n:ℝ)*log 2 - eulerMascheroniConstant := by linarith
  have hγup : (harmonic (2^n):ℝ) - (n:ℝ)*log 2 - eulerMascheroniConstant ≤ 1/(2:ℝ)^n := by
    linarith
  have hpc := sub_nonneg.mpr hp.1
  have hpc' : (∑' p, correction p) - (primeApprox n:ℝ) ≤ 1/(2:ℝ)^(n+1)+1/(2*(n:ℝ)) := by
    linarith [hp.2]
  rw [show (harmonic (2^n):ℝ) - (n:ℝ)*(logTwoApprox n:ℝ) - (primeApprox n:ℝ) -
      (eulerMascheroniConstant - ∑' p, correction p) =
      ((harmonic (2^n):ℝ) - (n:ℝ)*log 2 - eulerMascheroniConstant) +
      (n:ℝ)*(log 2 - (logTwoApprox n:ℝ)) + ((∑' p, correction p) - (primeApprox n:ℝ)) by ring]
  constructor
  · exact add_nonneg (add_nonneg hγlow hnonneg) hpc
  · refine (add_le_add (add_le_add hγup hscaled) hpc').trans ?_
    exact (add_le_add (add_le_add hr le_rfl) (add_le_add hr1 hr2)).trans_eq (by ring)

end Erdos796.MertensNumerics
