import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The square root in art. 262 defines a tower of forms, with leading coefficients
1, q, q², … . Only the choice of the same branch modulo q is important.
-/
namespace GaussSecond

lemma prime_cast_ne_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (q : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff, hq.dvd_iff_eq hp.ne_one]
  exact Ne.symm hne

lemma root_int {q : ℕ} {d : ℤ} (h : IsSquare (d : ZMod q)) :
    ∃ b : ℤ, (q : ℤ) ∣ b^2 - d := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective x
  refine ⟨b, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  push_cast
  rw [sq, ← hx, sub_self]

private theorem twice {q : ℕ} (hq : q.Prime) (ho : q ≠ 2)
    {d B : ℤ} (hd : ¬(q:ℤ) ∣ d) (hB : (q:ℤ) ∣ B^2 - d) :
    ¬ (q:ℤ) ∣ 2*B := by
  have hQ := Nat.prime_iff_prime_int.mp hq
  intro h
  rcases hQ.dvd_or_dvd h with h2|hb
  · have h2' : q ∣ 2 := by exact_mod_cast h2
    exact ho ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp h2').symm
  · apply hd
    have hx := dvd_sub (dvd_pow hb (by decide : 2 ≠ 0)) hB
    rwa [sub_sub_cancel] at hx

private theorem lift_one {q : ℕ} (hq : q.Prime) (ho : q ≠ 2)
    {d B : ℤ} (hd : ¬(q:ℤ) ∣ d) (hB : (q:ℤ) ∣ B^2 - d) (n : ℕ) :
    ∃ b : ℤ, (q:ℤ) ∣ b - B ∧ (q:ℤ)^n ∣ b^2 - d := by
  induction n with
  | zero => exact ⟨B, by simp, by simp⟩
  | succ n ih =>
    cases n with
    | zero => exact ⟨B, by simp, by simpa using hB⟩
    | succ n =>
      obtain ⟨b,hb,c,hc⟩ := ih
      have h1 : (q:ℤ) ∣ (q:ℤ)^(n+1) := dvd_pow_self _ (by omega)
      have h2 : (q:ℤ) ∣ b^2 - d := hc.symm ▸ h1.mul_right c
      obtain ⟨u,v,hu⟩ := (Nat.prime_iff_prime_int.mp hq).coprime_iff_not_dvd.mpr (twice hq ho hd h2)
      let m := (q:ℤ)^(n+1)
      change b^2 - d = m*c at hc
      obtain ⟨k,hk⟩ := show (q:ℤ) ∣ m from h1
      refine ⟨b - m*(c*v), ?_, ?_⟩
      · rw [sub_right_comm]
        exact dvd_sub hb (h1.mul_right _)
      · rw [pow_succ _ (n+1)]
        refine ⟨c*u + k*(c*v)^2, ?_⟩
        change (b - m*(c*v))^2 - d = m * q * _
        linear_combination hc - m*c*hu + m*(c*v)^2*hk

theorem form_tower {q : ℕ} (hq : q.Prime) (ho : q ≠ 2)
    {d : ℤ} (hd : ¬ (q:ℤ) ∣ d) (h : IsSquare (d : ZMod q)) :
    ∃ b c : ℕ → ℤ, (∀ n, b n ^ 2 - (q:ℤ)^n * c n = d) ∧
      (∀ i j, ¬ (q:ℤ) ∣ b i + b j) := by
  obtain ⟨B,hB⟩ := root_int h
  choose b hb hc using lift_one hq ho hd hB
  choose c hc using hc
  refine ⟨b,c, fun n => by linear_combination hc n, ?_⟩
  intro i j hqij
  apply twice hq ho hd hB
  convert dvd_sub hqij (dvd_add (hb i) (hb j)) using 1
  ring

end GaussSecond
