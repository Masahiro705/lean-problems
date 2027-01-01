/-
Adapted from TauCeti's QuadraticChar/Basic.lean (sum_comp_mul_sq), pinned in APPENDIX.md.
-/
import GaussFourth.Phase

open Finset
namespace GaussFourth
section
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem sum_comp_mul_sq {M : Type*} [AddCommGroup M] (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0)
    (g : F → M) : ∑ t : F, g (a * t ^ 2) = ∑ u : F, (1 + quadraticChar F (a * u)) • g u := by
  have hfib : ∑ t : F, g (a * t ^ 2) = ∑ s : F, (quadraticChar F s + 1) • g (a * s) := by
    rw [← sum_fiberwise univ (fun t : F ↦ t ^ 2) (fun t ↦ g (a * t ^ 2))]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [sum_congr rfl fun t ht ↦ by rw [(mem_filter.1 ht).2], sum_const,
      ← natCast_zsmul, ← quadraticChar_card_sqrts hF s, Set.toFinset_ofPred]
  rw [hfib]
  refine Fintype.sum_bijective (a * ·) (mulLeft_bijective₀ a ha) _ _ fun s ↦ ?_
  rw [← mul_assoc, ← sq, map_mul, quadraticChar_sq_one' ha, one_mul, add_comm (1 : ℤ)]
end

theorem prime_twist {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (a : ℤ)
    (ha : (a : ZMod p) ≠ 0) :
    ZMod.quadGaussSum a p =
      (legendreSym p a : ℂ) * ZMod.quadGaussSum 1 p := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hψ : (ZMod.stdAddChar : AddChar (ZMod p) ℂ) ≠ 1 := by
    simpa using (ZMod.isPrimitive_stdAddChar p) (one_ne_zero : (1 : ZMod p) ≠ 0)
  rw [ZMod.quadGaussSum_eq_sum_stdAddChar, ZMod.quadGaussSum_eq_sum_stdAddChar]
  simp only [Int.cast_one]
  rw [sum_comp_mul_sq hchar ha ZMod.stdAddChar,
    sum_comp_mul_sq hchar (one_ne_zero : (1 : ZMod p) ≠ 0) ZMod.stdAddChar]
  simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, add_mul, one_mul, sum_add_distrib,
    AddChar.sum_eq_zero_of_ne_one hψ, zero_add, map_mul, Int.cast_mul, mul_assoc, ← mul_sum]
  congr 1

theorem prime_evaluation {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (a : ℤ)
    (ha : (a : ZMod p) ≠ 0) :
    ZMod.quadGaussSum a p =
      (legendreSym p a : ℂ) * Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt p : ℂ) := by
  rw [prime_twist hp a ha, ZMod.quadGaussSum_one_of_odd_eq_I_pow ((Fact.out : p.Prime).odd_of_ne_two hp), mul_assoc]
end GaussFourth
