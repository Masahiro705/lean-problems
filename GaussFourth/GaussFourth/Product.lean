import GaussFourth.CRT
import GaussFourth.Twist
import Mathlib.Data.Nat.GCD.BigOperators

namespace GaussFourth
open Finset
open scoped BigOperators

abbrev PrimeNat := {p : ℕ // p.Prime}

instance (p : PrimeNat) : Fact (p.val.Prime) := ⟨p.property⟩

def modulus (P : Finset PrimeNat) : ℕ := ∏ p ∈ P, p.val

def cofactor (P : Finset PrimeNat) (p : PrimeNat) : ℕ := modulus (P.erase p)

theorem modulus_pos (P : Finset PrimeNat) : 0 < modulus P :=
  Finset.prod_pos fun p _ => p.property.pos

theorem cofactor_mul (P : Finset PrimeNat) {p : PrimeNat} (hp : p ∈ P) :
    p.val * cofactor P p = modulus P := Finset.mul_prod_erase P (fun q => q.val) hp

theorem cofactor_eq_div (P : Finset PrimeNat) {p : PrimeNat} (hp : p ∈ P) :
    cofactor P p = modulus P / p.val := by
  rw [← cofactor_mul P hp, Nat.mul_div_cancel_left _ p.property.pos]

theorem coprime_modulus {p : PrimeNat} {P : Finset PrimeNat} (hp : p ∉ P) :
    Nat.Coprime p.val (modulus P) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  exact (Nat.coprime_primes p.property q.property).mpr
    (fun h => hp (Subtype.ext h ▸ hq))

theorem cofactor_nonzero {P : Finset PrimeNat} (p : PrimeNat) :
    ((cofactor P p : ℕ) : ZMod p.val) ≠ 0 :=
  ((ZMod.isUnit_iff_coprime _ _).mpr (coprime_modulus (Finset.notMem_erase p P)).symm).ne_zero

theorem crt_product (P : Finset PrimeNat) (a : ℤ) :
    ZMod.quadGaussSum a (modulus P) =
      ∏ p ∈ P, ZMod.quadGaussSum (a * cofactor P p) p.val := by
  classical
  induction P using Finset.induction_on generalizing a with
  | empty => simp [modulus]
  | @insert p P hp ih =>
    haveI : NeZero p.val := ⟨p.property.ne_zero⟩
    haveI : NeZero (modulus P) := ⟨(modulus_pos P).ne'⟩
    rw [show modulus (insert p P) = p.val * modulus P by simp [modulus, hp],
      ZMod.quadGaussSum_mul_coprime (coprime_modulus hp), ih,
      Finset.prod_insert hp]
    apply congrArg₂ (· * ·)
    · rw [cofactor, Finset.erase_insert hp]
    · refine prod_congr rfl fun q hq => ?_
      have hqp : q ≠ p := fun e => hp (e ▸ hq)
      have he : cofactor (insert p P) q = p.val * cofactor P q := by
        unfold cofactor
        rw [Finset.erase_insert_of_ne hqp.symm, modulus, Finset.prod_insert
          (fun h => hp (Finset.mem_of_mem_erase h))]
        rfl
      rw [he, Nat.cast_mul]
      congr 1
      ring

def exponent (p : PrimeNat) : ℕ := (p.val - 1) / 2 % 2

def countThree (P : Finset PrimeNat) : ℕ :=
  (P.filter fun p => p.val % 4 = 3).card

theorem sum_exponent (P : Finset PrimeNat) (ho : ∀ p ∈ P, p.val ≠ 2) :
    ∑ p ∈ P, exponent p = countThree P := by
  classical
  calc
    _ = ∑ p ∈ P, if p.val % 4 = 3 then (1 : ℕ) else 0 := by
      refine sum_congr rfl fun p hp => ?_
      have hodd := Nat.odd_iff.mp (p.property.odd_of_ne_two (ho p hp))
      unfold exponent
      split_ifs <;> omega
    _ = _ := by simp [countThree]

theorem modulus_mod_four (P : Finset PrimeNat) (ho : ∀ p ∈ P, p.val ≠ 2) :
    modulus P % 4 = if countThree P % 2 = 0 then 1 else 3 := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [modulus, countThree]
  | @insert p P hp ih =>
    have hodd := Nat.odd_iff.mp (p.property.odd_of_ne_two (ho p (mem_insert_self _ _)))
    have hres : p.val % 4 = 1 ∨ p.val % 4 = 3 := by omega
    have hrest := ih (fun q hq => ho q (mem_insert_of_mem hq))
    rw [show modulus (insert p P) = p.val * modulus P by simp [modulus, hp], Nat.mul_mod, hrest]
    rcases hres with h1 | h3
    · have hh : p.val % 4 ≠ 3 := by omega
      have he : countThree (insert p P) = countThree P := by
        simp [countThree, Finset.filter_insert, hh]
      rw [he, h1]
      split_ifs <;> decide
    · have he : countThree (insert p P) = countThree P + 1 := by
        simp [countThree, Finset.filter_insert, h3, hp]
      rw [he, h3]
      split_ifs <;> omega

theorem phase_modulus (P : Finset PrimeNat) (ho : ∀ p ∈ P, p.val ≠ 2) :
    (modulus P - 1) / 2 % 2 = countThree P % 2 := by
  have h := modulus_mod_four P ho
  have hpos := modulus_pos P
  split_ifs at h <;> omega

theorem modulus_odd (P : Finset PrimeNat) (ho : ∀ p ∈ P, p.val ≠ 2) :
    Odd (modulus P) := by
  have h := modulus_mod_four P ho
  rw [Nat.odd_iff]
  split_ifs at h <;> omega

theorem factor_at_one (P : Finset PrimeNat) (ho : ∀ p ∈ P, p.val ≠ 2) :
    ZMod.quadGaussSum 1 (modulus P) =
      ((∏ p ∈ P, legendreSym p.val (cofactor P p : ℤ)) : ℂ) *
      Complex.I ^ countThree P * (Real.sqrt (modulus P) : ℂ) := by
  rw [crt_product, ← sum_exponent P ho, ← prod_pow_eq_pow_sum]
  simp only [one_mul]
  have h : (Real.sqrt (modulus P) : ℂ) = ∏ p ∈ P, (Real.sqrt p.val : ℂ) := by
    rw [← Complex.ofReal_prod, modulus, Nat.cast_prod, Real.sqrt_prod _ (fun _ _ => Nat.cast_nonneg _)]
  rw [h, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  exact prime_evaluation (ho p hp) _ (by exact_mod_cast cofactor_nonzero (P := P) p)

private theorem I_power_phase (m : ℕ) :
    Complex.I ^ (m % 2) = (-1 : ℂ) ^ (m/2) * Complex.I ^ m := by
  conv_rhs => arg 2; rw [← Nat.div_add_mod m 2]
  rw [pow_add, pow_mul, Complex.I_sq, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

theorem section32_half (P : Finset PrimeNat) (ho : ∀ p ∈ P, p.val ≠ 2) :
    ∏ p ∈ P, legendreSym p.val (cofactor P p : ℤ) = (-1 : ℤ) ^ (countThree P / 2) := by
  have h := factor_at_one P ho
  rw [ZMod.quadGaussSum_one_of_odd_eq_I_pow (modulus_odd P ho), phase_modulus P ho,
    I_power_phase] at h
  have hn : (Real.sqrt (modulus P) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (Nat.cast_pos.mpr (modulus_pos P))).ne'
  have e := mul_right_cancel₀ hn h
  have e' := mul_right_cancel₀ (pow_ne_zero _ Complex.I_ne_zero) e
  exact_mod_cast e'.symm

private theorem parity_triangular (m : ℕ) :
    (-1 : ℤ) ^ (m*(m-1)/2) = (-1 : ℤ) ^ (m/2) := by
  have h : (m*(m-1)/2) % 2 = (m/2) % 2 := by
    rw [← Nat.mod_mul_right_div_self _ 2 2, ← Nat.mod_mul_right_div_self m 2 2]
    norm_num
    rw [Nat.mul_mod m (m-1) 4]
    rcases m with _ | m
    · decide
    · have h₁ : m % 4 < 4 := Nat.mod_lt _ (by decide)
      have h₂ : (m+1) % 4 < 4 := Nat.mod_lt _ (by decide)
      have h₃ : (m+1)%4 = (m%4+1)%4 := by omega
      simp only [Nat.add_sub_cancel]
      rw [h₃]
      interval_cases (m%4) <;> decide
  have H (k : ℕ) : (-1 : ℤ)^k = (-1 : ℤ)^(k%2) := by
    conv_lhs => rw [← Nat.div_add_mod k 2]
    simp [pow_add, pow_mul]
  rw [H (m*(m-1)/2), H (m/2), h]

/-- Gauss, Summatio §32. The moduli are distinct odd primes by construction. -/
theorem section32 (P : Finset PrimeNat) (ho : ∀ p ∈ P, p.val ≠ 2) :
    ∏ p ∈ P, legendreSym p.val ((modulus P / p.val : ℕ) : ℤ) =
      (-1 : ℤ) ^ (countThree P * (countThree P - 1) / 2) := by
  rw [parity_triangular, ← section32_half P ho]
  refine prod_congr rfl fun p hp => ?_
  rw [cofactor_eq_div P hp]

/-- Gauss, Summatio §33, the two-prime specialization. -/
theorem section33 {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym p q * legendreSym q p = if p % 4 = 3 ∧ q % 4 = 3 then -1 else 1 := by
  let pp : PrimeNat := ⟨p, Fact.out⟩
  let qq : PrimeNat := ⟨q, Fact.out⟩
  have hne : pp ≠ qq := fun e => hpq (congrArg Subtype.val e)
  have h := section32 {pp,qq} (by intro r hr; simp only [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl <;> assumption)
  have hpq' : pp ∉ ({qq} : Finset PrimeNat) := by simpa using hne
  rw [Finset.prod_insert hpq', Finset.prod_singleton] at h
  rw [← cofactor_eq_div {pp,qq} (mem_insert_self pp {qq}),
    ← cofactor_eq_div {pp,qq} (mem_insert_of_mem (mem_singleton_self qq))] at h
  have hpco : cofactor {pp,qq} pp = q := by
    rw [cofactor, Finset.erase_insert hpq']
    simp [modulus, qq]
  have hqco : cofactor {pp,qq} qq = p := by
    rw [cofactor, Finset.erase_insert_of_ne hne, Finset.erase_singleton, Finset.insert_empty]
    simp [modulus, pp]
  rw [hpco, hqco] at h
  change legendreSym p q * legendreSym q p = _ at h
  have hc : countThree {pp,qq} =
      (if p % 4 = 3 then 1 else 0) + (if q % 4 = 3 then 1 else 0) := by
    calc
      _ = ∑ r ∈ ({pp,qq} : Finset PrimeNat), if r.val % 4 = 3 then (1 : ℕ) else 0 := by
        simp [countThree]
      _ = _ := by rw [Finset.sum_insert hpq', Finset.sum_singleton]
  rw [hc] at h
  by_cases H₁ : p % 4 = 3 <;> by_cases H₂ : q % 4 = 3 <;> simpa [H₁, H₂] using h

/-- The standard exponent notation for the same §33 proof. -/
theorem quadratic_reciprocity {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1 : ℤ) ^ (p/2 * (q/2)) := by
  rw [mul_comm, section33 hp hq hpq]
  have ep : (p / 2) % 2 = if p % 4 = 3 then 1 else 0 := by
    have h := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp)
    split_ifs <;> omega
  have eq : (q / 2) % 2 = if q % 4 = 3 then 1 else 0 := by
    have h := Nat.odd_iff.mp ((Fact.out : q.Prime).odd_of_ne_two hq)
    split_ifs <;> omega
  have H (k : ℕ) : (-1 : ℤ)^k = (-1 : ℤ)^(k%2) := by
    conv_lhs => rw [← Nat.div_add_mod k 2]
    simp [pow_add, pow_mul]
  rw [H (p/2*(q/2)), Nat.mul_mod, ep, eq]
  by_cases H₁ : p % 4 = 3 <;> by_cases H₂ : q % 4 = 3 <;> simp [H₁,H₂]

end GaussFourth
