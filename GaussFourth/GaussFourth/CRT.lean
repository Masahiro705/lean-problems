/-
Adapted from google-deepmind/formal-papers, GaussSum.lean, pinned in APPENDIX.md.
-/
import GaussFourth.Phase
namespace ZMod
open Complex Finset
/-- The CRT cross-product map `(x₁, x₂) ↦ m₂ * x₁.val + m₁ * x₂.val` into `ZMod (m₁ * m₂)`. -/
def crtCrossMap (m₁ m₂ : ℕ) (p : ZMod m₁ × ZMod m₂) : ZMod (m₁ * m₂) :=
  (m₂ * p.1.val + m₁ * p.2.val : ℕ)

/-- Defining formula for `ZMod.crtCrossMap`. -/
theorem crtCrossMap_def (m₁ m₂ : ℕ) (p : ZMod m₁ × ZMod m₂) :
    crtCrossMap m₁ m₂ p = (m₂ * p.1.val + m₁ * p.2.val : ℕ) := by rfl

/-- Reducing `crtCrossMap m₁ m₂ p` modulo `m₁` yields `(m₂ : ZMod m₁) * p.1`. -/
theorem castHom_fst_crtCrossMap (m₁ m₂ : ℕ) [NeZero m₁] (p : ZMod m₁ × ZMod m₂) :
    ZMod.castHom (dvd_mul_right m₁ m₂) (ZMod m₁) (crtCrossMap m₁ m₂ p) = (m₂ : ZMod m₁) * p.1 := by
  rw [crtCrossMap_def, map_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]

/-- Reducing `crtCrossMap m₁ m₂ p` modulo `m₂` yields `(m₁ : ZMod m₂) * p.2`. -/
theorem castHom_snd_crtCrossMap (m₁ m₂ : ℕ) [NeZero m₂] (p : ZMod m₁ × ZMod m₂) :
    ZMod.castHom (dvd_mul_left m₂ m₁) (ZMod m₂) (crtCrossMap m₁ m₂ p) = (m₁ : ZMod m₂) * p.2 := by
  rw [crtCrossMap_def, map_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, zero_add]

/-- For coprime nonzero moduli `m₁, m₂`, `crtCrossMap m₁ m₂` is a bijection. -/
theorem bijective_crtCrossMap {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hcop : Nat.Coprime m₁ m₂) :
    Function.Bijective (crtCrossMap m₁ m₂) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun p q h ↦ Prod.ext ?_ ?_, by simp [ZMod.card]⟩
  · have h₁ := congr_arg (ZMod.castHom (dvd_mul_right m₁ m₂) (ZMod m₁)) h
    rw [castHom_fst_crtCrossMap, castHom_fst_crtCrossMap] at h₁
    exact ((ZMod.isUnit_iff_coprime m₂ m₁).mpr hcop.symm).mul_left_cancel h₁
  · have h₂ := congr_arg (ZMod.castHom (dvd_mul_left m₂ m₁) (ZMod m₂)) h
    rw [castHom_snd_crtCrossMap, castHom_snd_crtCrossMap] at h₂
    exact ((ZMod.isUnit_iff_coprime m₁ m₂).mpr hcop).mul_left_cancel h₂

/-- The standard additive character factors multiplicatively across `crtCrossMap m₁ m₂`. -/
@[simp, grind =]
theorem stdAddChar_crtCrossMap (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] (p : ZMod m₁ × ZMod m₂) :
    ZMod.stdAddChar (crtCrossMap m₁ m₂ p) = ZMod.stdAddChar p.1 * ZMod.stdAddChar p.2 := by
  have hm₁ : (m₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m₁)
  have hm₂ : (m₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m₂)
  conv_lhs =>
    rw [show crtCrossMap m₁ m₂ p =
        (((p.1.val : ℤ) * m₂ + (p.2.val : ℤ) * m₁ : ℤ) : ZMod (m₁ * m₂)) by
      rw [crtCrossMap_def]; push_cast; ring, ZMod.stdAddChar_coe]
  conv_rhs =>
    rw [show p.1 = ((p.1.val : ℤ) : ZMod m₁) by simp,
      show p.2 = ((p.2.val : ℤ) : ZMod m₂) by simp,
      ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← exp_add]
  congr 1; push_cast; field_simp


theorem crtCrossMap_twisted_sq {m n : ℕ} [NeZero m] [NeZero n]
    (hcop : Nat.Coprime m n) (a : ℤ) (x : ZMod m) (y : ZMod n) :
    (a : ZMod (m*n)) * crtCrossMap m n (x,y)^2 =
      crtCrossMap m n (((a : ZMod m) * n) * x^2, ((a : ZMod n) * m) * y^2) := by
  let lhs : ZMod (m*n) := (a : ZMod (m*n)) * crtCrossMap m n (x,y)^2
  let rhs : ZMod (m*n) := crtCrossMap m n (((a : ZMod m) * n) * x^2, ((a : ZMod n) * m) * y^2)
  have h₁ : ZMod.castHom (dvd_mul_right m n) (ZMod m) lhs =
      ZMod.castHom (dvd_mul_right m n) (ZMod m) rhs := by
    dsimp only [lhs, rhs]
    rw [map_mul, map_intCast, map_pow, castHom_fst_crtCrossMap, castHom_fst_crtCrossMap]
    ring
  have h₂ : ZMod.castHom (dvd_mul_left n m) (ZMod n) lhs =
      ZMod.castHom (dvd_mul_left n m) (ZMod n) rhs := by
    dsimp only [lhs, rhs]
    rw [map_mul, map_intCast, map_pow, castHom_snd_crtCrossMap, castHom_snd_crtCrossMap]
    ring
  obtain ⟨z,hz⟩ := (bijective_crtCrossMap hcop).2 lhs
  obtain ⟨w,hw⟩ := (bijective_crtCrossMap hcop).2 rhs
  rw [← hz, ← hw] at h₁ h₂
  rw [castHom_fst_crtCrossMap, castHom_fst_crtCrossMap] at h₁
  rw [castHom_snd_crtCrossMap, castHom_snd_crtCrossMap] at h₂
  have e : z = w := Prod.ext
    (((ZMod.isUnit_iff_coprime n m).mpr hcop.symm).mul_left_cancel h₁)
    (((ZMod.isUnit_iff_coprime m n).mpr hcop).mul_left_cancel h₂)
  exact hz.symm.trans (e ▸ hw)

theorem quadGaussSum_mul_coprime {m n : ℕ} [NeZero m] [NeZero n]
    (hc : Nat.Coprime m n) (a : ℤ) :
    quadGaussSum a (m*n) = quadGaussSum (a*n) m * quadGaussSum (a*m) n := by
  haveI : NeZero (m*n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  rw [quadGaussSum_eq_sum_stdAddChar, quadGaussSum_eq_sum_stdAddChar, quadGaussSum_eq_sum_stdAddChar]
  rw [Finset.sum_mul_sum]
  calc
    _ = ∑ z : ZMod m × ZMod n,
      ZMod.stdAddChar ((a : ZMod (m*n)) * crtCrossMap m n z ^ 2) := by
      symm
      exact Fintype.sum_bijective (crtCrossMap m n) (bijective_crtCrossMap hc) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [crtCrossMap_twisted_sq hc, stdAddChar_crtCrossMap]
      push_cast
      rfl
end ZMod
