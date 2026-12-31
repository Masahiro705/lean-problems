import GaussSecond.Character

/-!
# Representatives avoiding a prescribed integer

The first column (1 + s t, t) of a determinant-one matrix includes the
three test vectors (1,0), (0,1), (1,1). The Chinese remainder theorem
applied to s and t keeps that column primitive throughout the construction.
-/

namespace GaussSecond.ClassicalProof

/-- Primitivity of the three coefficients is detected prime by prime. -/
theorem coeff_primitive {a b c : ℤ}
    (h : ∀ p : ℕ, p.Prime → ¬ ((p:ℤ) ∣ a ∧ (p:ℤ) ∣ 2*b ∧ (p:ℤ) ∣ c)) :
    ∃ i j k : ℤ, a*i + 2*b*j + c*k = 1 := by
  let g : ℤ := Int.gcd a (2*b)
  have hg : IsCoprime g c := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hn
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
    have hpg := dvd_trans (Int.natCast_dvd_natCast.mpr hd) (Int.gcd_dvd_left g c)
    exact h p hp ⟨dvd_trans hpg (Int.gcd_dvd_left a (2*b)),
      dvd_trans hpg (Int.gcd_dvd_right a (2*b)),
      dvd_trans (Int.natCast_dvd_natCast.mpr hd) (Int.gcd_dvd_right g c)⟩
  obtain ⟨s,t,he⟩ := hg
  refine ⟨s * Int.gcdA a (2*b), s * Int.gcdB a (2*b), t, ?_⟩
  unfold g at he
  rw [Int.gcd_eq_gcd_ab] at he
  linear_combination he

private lemma test_prime {a b c : ℤ} (hprim : ∃ i j k : ℤ, a*i+2*b*j+c*k=1)
    {p : ℕ} (hp : p.Prime) :
    ∃ s t : ℤ, IsCoprime (evalForm a b c (1+s*t) t) (p:ℤ) := by
  have P := Nat.prime_iff_prime_int.mp hp
  by_cases ha : (p:ℤ) ∣ a
  · by_cases hc : (p:ℤ) ∣ c
    · refine ⟨0,1,?_⟩
      simp only [evalForm, add_zero, one_pow, mul_one]
      apply IsCoprime.symm
      apply P.coprime_iff_not_dvd.mpr
      intro hd
      have hb : (p:ℤ) ∣ 2*b := by
        rw [dvd_add_left hc, dvd_add_right ha] at hd
        exact hd
      obtain ⟨i,j,k,h⟩ := hprim
      apply P.not_dvd_one
      rw [← h]
      exact dvd_add (dvd_add (ha.mul_right _) (hb.mul_right _)) (hc.mul_right _)
    · exact ⟨-1,1,by simpa [evalForm] using (P.coprime_iff_not_dvd.mpr hc).symm⟩
  · exact ⟨0,0,by simpa [evalForm] using (P.coprime_iff_not_dvd.mpr ha).symm⟩

private lemma glue {m n : ℤ} (hmn : IsCoprime m n) (x y : ℤ) :
    ∃ z : ℤ, x ≡ z [ZMOD m] ∧ y ≡ z [ZMOD n] := by
  obtain ⟨u,v,he⟩ := hmn
  refine ⟨x + m*(u*(y-x)), Int.modEq_iff_dvd.mpr ⟨u*(y-x), by ring⟩,
    Int.modEq_iff_dvd.mpr ⟨v*(x-y), ?_⟩⟩
  linear_combination (y-x)*he

private lemma transfer {a b c s t S T m : ℤ}
    (h : IsCoprime (evalForm a b c (1+s*t) t) m)
    (hs : s ≡ S [ZMOD m]) (ht : t ≡ T [ZMOD m]) :
    IsCoprime (evalForm a b c (1+S*T) T) m := by
  have hx := (Int.ModEq.refl 1).add (hs.mul ht)
  have he : evalForm a b c (1+s*t) t ≡ evalForm a b c (1+S*T) T [ZMOD m] :=
    (((Int.ModEq.refl a).mul (hx.pow 2)).add
      (((Int.ModEq.refl (2*b)).mul hx).mul ht)).add ((Int.ModEq.refl c).mul (ht.pow 2))
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp he
  rw [sub_eq_iff_eq_add'.mp hk]
  exact h.add_mul_left_left _

private lemma avoid_nat {a b c : ℤ} (hprim : ∃ i j k : ℤ, a*i+2*b*j+c*k=1)
    (L : ℕ) (hL : L ≠ 0) :
    ∃ s t : ℤ, IsCoprime (evalForm a b c (1+s*t) t) (L:ℤ) := by
  induction L using Nat.recOnPrimeCoprime with
  | zero => exact (hL rfl).elim
  | prime_pow p n hp =>
    obtain ⟨s,t,h⟩ := test_prime hprim hp
    exact ⟨s,t,by rw [Nat.cast_pow]; exact h.pow_right⟩
  | coprime m n hm hn hmn ih ik =>
    obtain ⟨s,t,h⟩ := ih (by omega)
    obtain ⟨u,v,k⟩ := ik (by omega)
    obtain ⟨S,hs,hu⟩ := glue hmn.isCoprime s u
    obtain ⟨T,ht,hv⟩ := glue hmn.isCoprime t v
    rw [Nat.cast_mul]
    exact ⟨S,T,(transfer h hs ht).mul_right (transfer k hu hv)⟩

/-- A proper change of variables makes the leading coefficient prime to L. -/
theorem avoid {a b c L : ℤ} (hprim : ∃ i j k : ℤ, a*i+2*b*j+c*k=1) (hL : L ≠ 0) :
    ∃ r s t u : ℤ, r*u-s*t=1 ∧ IsCoprime (evalForm a b c r t) L := by
  obtain ⟨s,t,h⟩ := avoid_nat hprim L.natAbs (Int.natAbs_ne_zero.mpr hL)
  rw [Int.natCast_natAbs] at h
  exact ⟨1+s*t,s,t,1,by ring,IsCoprime.abs_right_iff _ _ |>.mp h⟩

end GaussSecond.ClassicalProof
