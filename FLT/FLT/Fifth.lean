-- Adapted for lean-problems/FLT from FLTspeedrun proof-lines (Apache-2.0). See NOTICE.
module
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Int.Basic

/-! The only remaining auxiliary-prime test is q = 101 for fifth powers. -/
namespace ATGFLT

/-- Divide by y^p modulo q. Every nonzero pth power then has nth power 1. -/
private theorem auxiliary {x y z p : ℕ} (eq : x^p + y^p = z^p) (n : ℕ) (hq : (p*n+1).Prime)
    (test : ∀ a : Fin (p*n+1), (a.val^p+1)^n % (p*n+1) = 1 → a.val = 0) :
    p*n+1 ∣ x ∨ p*n+1 ∣ y ∨ p*n+1 ∣ z := by
  let : Fact (p*n+1).Prime := ⟨hq⟩
  let : Fact (1 < p*n+1) := ⟨hq.one_lt⟩
  by_contra! h
  simp only [← ZMod.natCast_eq_zero_iff] at h
  obtain ⟨hx,hy,hz⟩ := h
  apply div_ne_zero hx hy
  apply (ZMod.val_eq_zero _).mp
  refine test ⟨_, ZMod.val_lt ((x:ZMod (p*n+1)) / (y:ZMod (p*n+1)))⟩ ?_
  dsimp only
  rw [← ZMod.val_natCast, Nat.cast_pow, Nat.cast_add, Nat.cast_pow,
    Nat.cast_one, ZMod.natCast_zmod_val]
  refine (congrArg ZMod.val ?_).trans (ZMod.val_one (p*n+1))
  rw [div_pow, div_add_one (pow_ne_zero p hy), ← Nat.cast_pow, ← Nat.cast_pow,
    ← Nat.cast_add, eq, Nat.cast_pow, Nat.cast_pow, ← div_pow, ← pow_mul]
  exact ZMod.pow_card_sub_one_eq_one (div_ne_zero hz hy)

private theorem separate {a b : ℤ} (h : 101^5 ∣ a*b) :
    101^5 ∣ a ∨ 101^5 ∣ b ∨ 101 ∣ a ∧ 101 ∣ b := by
  have hp : Prime (101 : ℤ) := by decide
  by_cases ha : 101 ∣ a
  · by_cases hb : 101 ∣ b
    · exact .inr (.inr ⟨ha,hb⟩)
    · exact .inl (hp.pow_dvd_of_dvd_mul_right 5 hb h)
  · exact .inr (.inl (hp.pow_dvd_of_dvd_mul_left 5 ha h))

private lemma distinct {a b x y u v : ℤ} (nb : ¬ 101 ∣ b) (h : 101 ∣ x*a+y*b)
    (k : 101 ∣ u*a+v*b) (det : ¬ 101 ∣ x*v-u*y) : False := by
  have hp : Prime (101 : ℤ) := by decide
  apply nb
  refine (hp.dvd_mul.mp ?_).resolve_left det
  convert dvd_sub (dvd_mul_of_dvd_right k x) (dvd_mul_of_dvd_right h u) using 1
  ring

/- The five linear factors have distinct projective roots modulo 101.
Expressing their slopes as small rational numbers makes all factors
smaller than 101^5 in absolute value for |a|, |b| below 16384. -/
set_option maxHeartbeats 350000 in
private theorem roots {a b : ℤ} (h : 101^5 ∣ a^5-b^5) (cop : ¬(101 ∣ a ∧ 101 ∣ b)) :
    101^5 ∣ a-b ∨ 101^5 ∣ 7111*a-24504*b ∨ 101^5 ∣ 24504*a-7111*b ∨
    101^5 ∣ 6657*a+64081*b ∨ 101^5 ∣ 64081*a+6657*b := by
  have hp : Prime (101 : ℤ) := by decide
  have hh : 101^5 ∣ (a-b) * (7111*a-24504*b) * (24504*a-7111*b) *
      (6657*a+64081*b) * (64081*a+6657*b) := by
    convert dvd_add (dvd_mul_of_dvd_right h 74331945498931848)
      (dvd_mul_right (101^5) (35318763*a^4*b - 285346685*a^3*b^2 +
        285346685*a^2*b^3 - 35318763*a*b^4)) using 1
    ring
  have nb (hb : 101 ∣ b) : False := by
    apply cop
    refine ⟨hp.dvd_of_dvd_pow (n := 5) ?_, hb⟩
    have div : 101 ∣ a^5-b^5 := dvd_trans (dvd_pow_self _ (by decide : 5 ≠ 0)) h
    simpa using dvd_add div (hb.trans (dvd_pow_self _ (by decide : 5 ≠ 0)))
  repeat' rcases separate hh with hh|hh|hh
  all_goals try simp only [hp.dvd_mul] at hh
  all_goals try solve | repeat' first | exact hh | exact Or.inl hh | right
  all_goals
    rw [show a-b = 1*a+(-1)*b by ring] at hh
    simp only [sub_eq_add_neg, ← neg_mul] at hh
    obtain ⟨left,right⟩ := hh
    repeat' (refine Or.elim left ?_ ?_ <;> clear left <;> intro left)
    all_goals exact (distinct nb left right (by decide)).elim

set_option maxHeartbeats 800000 in
private theorem fifth {a b z : ℤ} (hab : b < a) (hb : -16384 < b) (ha : a < 16384)
    (eq : a^5-b^5=z^5) (hz : 101 ∣ z) (cop : ¬(101 ∣ a ∧ 101 ∣ b)) : False := by
  have div : (101:ℤ)^5 ∣ a^5 - b^5 := eq.symm ▸ pow_dvd_pow_of_dvd hz _
  have ready := roots div cop
  -- Each vanishing factor gives a lattice line. Use Bézout to parametrize it.
  clear eq cop div hz z
  rcases ready with h|h|h|h|h <;> obtain ⟨k,hk⟩ := h <;>
    have : k = 0 := by norm_num at hk; omega
  all_goals rw [this, mul_zero] at hk
  · grind
  · have : ∃ t, a = 24504*t ∧ b = 7111*t := ⟨1572*a-5417*b, by grind, by grind⟩
    obtain ⟨t,_,_⟩ := this
    grind
  · have : ∃ t, b = 24504*t ∧ a = 7111*t := ⟨1572*b-5417*a, by grind, by grind⟩
    obtain ⟨t,_,_⟩ := this
    grind
  · have : ∃ t, a = -64081*t ∧ b = 6657*t := ⟨1241*a+11946*b, by grind, by grind⟩
    obtain ⟨t,_,_⟩ := this
    grind
  · have : ∃ t, b = -64081*t ∧ a = 6657*t := ⟨1241*b+11946*a, by grind, by grind⟩
    obtain ⟨t,_,_⟩ := this
    grind

public theorem no_small_fifth {x y z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (eq : x^5 + y^5 = z^5) (small : z^5 < 2^70)
    (cop : (x^5).Coprime (y^5)) : False := by
  have xz : x < z := lt_of_pow_lt_pow_left 5 (by have := pow_pos hy 5; omega)
  have yz : y < z := lt_of_pow_lt_pow_left 5 (by have := pow_pos hx 5; omega)
  have hz : z < 16384 := lt_of_pow_lt_pow_left 5 (small.trans_le (by decide))
  have n : ¬(101 ∣ x ∧ 101 ∣ y) := by
    rintro ⟨a,b⟩
    have d := Nat.dvd_gcd (a.trans (dvd_pow_self x (by decide : 5 ≠ 0)))
      (b.trans (dvd_pow_self y (by decide : 5 ≠ 0)))
    rw [cop.gcd_eq_one] at d
    grind
  have e : (x:ℤ)^5 + (y:ℤ)^5 = (z:ℤ)^5 := by exact_mod_cast eq
  rcases auxiliary eq 20 (by decide) (by decide +kernel) with h|h|h
  · apply fifth (a := z) (b := y) (z := x) <;> omega
  · apply fifth (a := z) (b := x) (z := y) <;> omega
  · apply fifth (a := x) (b := -(y:ℤ)) (z := z) <;> first | omega | grind

end ATGFLT
