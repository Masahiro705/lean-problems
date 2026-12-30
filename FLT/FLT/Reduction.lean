-- Adapted for lean-problems/FLT from FLTspeedrun proof-lines (Apache-2.0). See NOTICE.
-- Revised for ShortFLT9.
module
public import FLT.Height
public import FLT.ATG.Spectral.Bounds.Inequality
public import FLT.Cyclic.LocalEstimate
public import FLT.Cyclic.Bridge
public import FLT.Fifth
public import FLT.Parity
public import Mathlib.NumberTheory.FLT.Three
public import Mathlib.NumberTheory.FLT.Four
set_option autoImplicit false
namespace OAI.NumberTheory.Beal
/-- The sole input from the diagonal argument is the four-terminal obstruction. -/
public theorem flt_of_noCrossing (hc : OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing) :
    FermatLastTheorem := by
  have global := Cyclic.global_of_spectral (Spectral.inequality hc) Cyclic.localBridge
  refine FermatLastTheorem.of_odd_primes fun p hp ho => ?_
  have alt : p = 3 ∨ 5 ≤ p := by
    have := hp.two_le
    obtain ⟨k,hk⟩ := ho
    omega
  rcases alt with rfl | h
  · exact fermatLastTheoremThree
  refine fermatLastTheoremWith_of_fermatLastTheoremWith_coprime fun a b c ha hb _ hg eq => ?_
  have ab : (a^p).Coprime (b^p) := by
    refine Nat.coprime_of_dvd fun q hq qa qb => ?_
    have qc : q ∣ c^p := eq ▸ dvd_add qa qb
    have hd : q ∣ Finset.gcd {a,b,c} id := by
      rw [Finset.dvd_gcd_iff]
      simp [hq.dvd_of_dvd_pow qa, hq.dvd_of_dvd_pow qb, hq.dvd_of_dvd_pow qc]
    exact hq.not_dvd_one (hg ▸ hd)
  replace ha := Nat.pos_of_ne_zero ha
  replace hb := Nat.pos_of_ne_zero hb
  by_cases h5 : p = 5
  · subst p
    exact ATGFLT.no_small_fifth ha hb eq (Cyclic.Fiber.fermat_bound global ha hb ab eq.symm h) ab
  have h7 : 7 ≤ p := by obtain ⟨k,hk⟩ := ho; omega
  exact ATGFLT.closeLarge ha hb ho h7 eq ab
    (Cyclic.Fiber.fermat_bound_seven global ha hb ab eq.symm h7)
    (Cyclic.Fiber.fermat_bound_even_sharp global ha hb ab eq.symm h7)
end OAI.NumberTheory.Beal
