import GaussSecond.Lift
import GaussSecond.Order
import GaussSecond.Pell
import GaussSecond.Descent

/-!
# Art. 261 for a signed prime determinant

The finite-order argument only needs one sequence of forms at a time.
We descend along powers of 2 in the order, using the diagonal forms for
the possible ambiguous obstruction. This proves the one-character bound
also for composite positive odd leading coefficients.
-/
namespace GaussSecond

theorem power_principal {q : ℕ} (hq : q.Prime) (ho : q ≠ 2)
    {d : ℤ} (hns : ∀ z : ℤ, z^2 ≠ d)
    (hd : ¬ (q:ℤ) ∣ d) (h : IsSquare (d : ZMod q)) :
    ∃ n : ℕ, 0 < n ∧ ∃ x y : ℤ, x^2 - d*y^2 = (q:ℤ)^n ∧ ¬ (q:ℤ) ∣ y := by
  obtain ⟨b,c,hbc,hcop⟩ := form_tower hq ho hd h
  exact norm_power hq hns b c hbc hcop

/-- Extend the character constraints from prime leading coefficients to products. -/
theorem on_factors (P : ℕ → Prop) (one : P 1)
    (mul : ∀ a b, P a → P b → P (a*b)) {n : ℕ}
    (hn : n ≠ 0) (step : ∀ l : ℕ, l.Prime → l ∣ n → P l) : P n := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one => exact one
  | prime l hl => exact step l hl (dvd_refl _)
  | mul a b ia ib =>
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
    exact mul a b (ia ha fun l hl h => step l hl (dvd_trans h (dvd_mul_right a b)))
      (ib hb fun l hl h => step l hl (dvd_trans h (dvd_mul_left b a)))

theorem root_of_dvd {a : ℕ} {B d : ℤ} (h : (a:ℤ) ∣ B^2 - d)
    {l : ℕ} (hl : l ∣ a) : IsSquare (d : ZMod l) := by
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr
    (dvd_trans (Int.natCast_dvd_natCast.mpr hl) h)
  push_cast at hh
  exact ⟨B, (sub_eq_zero.mp hh).symm.trans (sq _)⟩

/-- The symbol of −1 for primes 1 mod 4, obtained from the principal form. -/
theorem minus_one_of_one {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    legendreSym p (-1) = 1 := by
  obtain ⟨u,v,h⟩ := negative_pell (p:=p) Fact.out hp4
  apply (legendreSym.eq_one_iff p (by simp : ((-1 : ℤ) : ZMod p) ≠ 0)).mpr
  have h' := congrArg (Int.castRingHom (ZMod p)) h
  refine ⟨u, ?_⟩
  simpa [sq] using h'.symm

/-- A properly represented odd positive leading coefficient coprime to
the signed prime determinant has the character of the principal form. -/
theorem genus_one {p : ℕ} [Fact p.Prime] {d : ℤ}
    (hd : d = (p:ℤ) ∨ d = -(p:ℤ)) (h4 : d % 4 = 1)
    {a : ℕ} (ha : ¬ 2 ∣ a) (hp : ¬ p ∣ a)
    {B : ℤ} (hb : (a:ℤ) ∣ B^2 - d) : legendreSym p a = 1 := by
  have H : p.Prime := Fact.out
  have hns : ∀ z : ℤ, z ^ 2 ≠ d := by
    intro z hz
    rcases hd with h|h
    · exact (Nat.prime_iff_prime_int.mp H).not_isSquare
        ((isSquare_iff_exists_sq _).mpr ⟨z, h.symm.trans hz.symm⟩)
    · have := H.pos
      have := sq_nonneg z
      omega
  refine on_factors (fun m => legendreSym p m = 1) (by simp)
    (fun m n hm hn => by rw [Nat.cast_mul, legendreSym.mul, hm, hn, mul_one])
    (fun h => ha (h ▸ dvd_zero _)) ?_
  intro q hq hqa
  let : Fact q.Prime := ⟨hq⟩
  have h2 : q ≠ 2 := fun h => ha (h ▸ hqa)
  have hne : p ≠ q := fun h => hp (h.symm ▸ hqa)
  have hqd : ¬ (q:ℤ) ∣ d := by
    have h' : ¬(q:ℤ) ∣ (p:ℤ) := by
      rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hq H]
      exact Ne.symm hne
    rcases hd with h|h <;> simpa [h] using h'
  obtain ⟨n,hn,x,y,e,prim⟩ :=
    power_principal hq h2 hns hqd (root_of_dvd hb hqa)
  apply (legendreSym.eq_one_iff' p (prime_cast_ne_zero H hq hne)).mpr
  exact descent h2 hne hd h4 (fun h => by subst d; exact negative_pell H (by omega)) hn e prim

end GaussSecond
