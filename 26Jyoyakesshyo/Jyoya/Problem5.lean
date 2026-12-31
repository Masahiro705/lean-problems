import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # 5. A prime exponent and a quadratic denominator -/

namespace Jyoya.Problem5

private theorem order {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (ho : r ≠ 2) (h : r ∣ 9^p - 1) :
    p ∣ r - 1 ∧ (9 : ZMod r)^p = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have h9 : (9 : ZMod r)^p = 1 := by
    have he := (Nat.modEq_iff_dvd' (by exact Nat.one_le_pow _ _ (by decide : 0 < 9))).mpr h
    simpa using ((ZMod.natCast_eq_natCast_iff _ _ _).mpr he).symm
  have hn : (9 : ZMod r) ≠ 0 := by
    intro hz
    simp [hz, hp.ne_zero] at h9
  have hne : (9 : ZMod r) ≠ 1 := by
    intro hh
    have h8 : r ∣ 2 ^ 3 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      linear_combination hh
    exact ho ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h8))
  have he := (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one h9)).resolve_left
    (mt orderOf_eq_one_iff.mp hne)
  exact ⟨he ▸ ZMod.orderOf_dvd_card_sub_one hn, h9⟩

private theorem residue {p N : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h4 : N % 4 = 1) (hN : N < p^2) (hd : N ∣ 9^p - 1) :
    p ∣ N-1 ∧ N % 3 = 1 := by
  by_cases h : N = 1
  · simp [h]
  have hpr : N.Prime := by
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro m hm hs hmd
    obtain ⟨r,hr,hrm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have hrN := hrm.trans hmd
    have hr2 : r ≠ 2 := by rintro rfl; omega
    have hor := (order hp hr hr2 (hrN.trans hd)).1
    have := Nat.le_of_dvd (by have := hr.two_le; omega : 0 < r-1) hor
    have := Nat.le_of_dvd (by omega : 0 < m) hrm
    have := Nat.sqrt_lt'.mpr hN
    omega
  have : Fact N.Prime := ⟨hpr⟩
  obtain ⟨hpN,h9⟩ := order hp hpr (by omega) hd
  have hcop : Nat.Coprime p 4 := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (show p ∣ 2^2 from h2)))
  obtain ⟨a,ha⟩ := hcop.mul_dvd_of_dvd_of_dvd hpN (by omega)
  have h3 : (3 : ZMod N) ≠ 0 := by
    intro hz
    rw [show (9 : ZMod N) = 3^2 by norm_num, hz] at h9
    simp [hp.ne_zero] at h9
  have hs : IsSquare ((3 : ℕ) : ZMod N) := by
    rw [Nat.cast_ofNat, ZMod.euler_criterion N h3,
      show N/2 = 2*p*a by rw [show p*4*a = 4*(p*a) by ring] at ha; rw [mul_assoc]; omega,
      pow_mul, pow_mul, show (3 : ZMod N)^2 = 9 by norm_num, h9, one_pow]
  have hr := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by decide : 3 ≠ 2)).mp hs
  have hv : ∀ z : ZMod 3, IsSquare z → z = 0 ∨ z = 1 := by
    rintro _ ⟨b,rfl⟩
    fin_cases b <;> decide
  rcases hv _ hr with hz|ho
  · have : N ∣ 3 := by
      have he := (ZMod.natCast_eq_zero_iff N 3).mp hz
      have hn := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp he
      omega
    have := Nat.le_of_dvd (by decide : 0 < 3) this
    omega
  · exact ⟨hpN, by rw [← ZMod.val_natCast, ho]; decide⟩

theorem solution (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (∃ k : ℕ, 0 < k ∧ ((9 : ℚ)^p - 1) / ((p : ℚ)^2 - 32 * (q : ℚ)^2) = k) ↔
      p = 17 ∧ q = 3 := by
  constructor
  · rintro ⟨k,hk,he⟩
    have hm : (1 : ℚ) < 9^p := one_lt_pow₀ (by norm_num) hp.ne_zero
    have hk' : (0 : ℚ) < k := by exact_mod_cast hk
    have hden : 0 < (p : ℚ)^2 - 32*(q : ℚ)^2 := by
      by_contra! hn
      exact hk'.not_ge (he ▸ div_nonpos_of_nonneg_of_nonpos (by linarith) hn)
    have hl : 32*q^2 < p^2 := by exact_mod_cast (sub_pos.mp hden)
    have h5 : 5 ≤ p := by nlinarith [hq.two_le]
    have hp2 : p ≠ 2 := by omega
    let N := p^2 - 32*q^2
    have hn : N + 32*q^2 = p^2 := Nat.sub_add_cancel hl.le
    have hd : N ∣ 9^p - 1 := by
      refine ⟨k, ?_⟩
      have he' := (div_eq_iff hden.ne').mp he
      have hnat : 9^p = 1 + (p^2 - 32*q^2)*k := by
        have he'' : (9 : ℚ)^p = 1 + (↑(p^2 - 32*q^2 : ℕ) : ℚ)*k := by
          rw [Nat.cast_sub hl.le]
          push_cast
          linarith
        exact_mod_cast he''
      rw [hnat, Nat.add_sub_cancel_left]
    have h4 : N % 4 = 1 := by
      obtain ⟨u,hu⟩ := hp.odd_of_ne_two hp2
      have : N + 32*q^2 = 4*(u*u+u)+1 := by rw [hn,hu]; ring
      omega
    obtain ⟨hpN,h3⟩ := residue hp hp2 h4 (by nlinarith [hq.two_le]) hd
    have hs : p^2 % 3 = 1 := by
      have hnp : ¬ 3 ∣ p := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
        omega
      rw [sq, Nat.mul_mod]
      have : p%3 = 1 ∨ p%3 = 2 := by omega
      rcases this with h|h <;> rw [h]
    have hq3 := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ q^2 by omega)
    have eq := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hq3).symm
    subst q
    have h289 : p ∣ 17^2 := by
      have hdiv := Nat.dvd_sub (dvd_pow_self p (by decide : 2 ≠ 0)) hpN
      rwa [show p^2 - (N-1) = 17^2 by omega] at hdiv
    exact ⟨(Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17)).mp
      (hp.dvd_of_dvd_pow h289), rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨9^17 - 1, by norm_num, by norm_num⟩

end Jyoya.Problem5
