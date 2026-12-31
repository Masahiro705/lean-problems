import GaussSecond.Classical.Normal
import GaussSecond.Classical.Unitary
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting marked representatives at all nonsquare determinants

The mirror of parameter zero gives a coprime factorization of D.  Parameter
one gives a second family of the same size, precisely when D is 3 modulo
4 or divisible by 8.  For negative D only positive leading coefficients
are used.  For positive D both signs occur.
-/

namespace GaussSecond.ClassicalProof

private abbrev Diagonal (D : ℤ) := {F : Primitive D // F.f.b = 0}
private abbrev Half (D : ℤ) := {F : Primitive D // F.f.a = 2*F.f.b}
private abbrev Factors (D N : ℤ) :=
  {z : ℤ × ℤ // z.1*z.2 = N ∧ IsCoprime z.1 z.2 ∧ (D < 0 → 0 < z.1)}

variable {D N : ℤ}

private def splitLabels (hn : ∀ z : ℤ, z^2 ≠ D) :
    Diagonal D ⊕ Half D ≃ Normal D where
  toFun
    | .inl F => ⟨F.1, .inl F.2⟩
    | .inr F => ⟨F.1, .inr F.2⟩
  invFun F := if hb : F.val.f.b = 0 then .inl ⟨F.val,hb⟩
    else .inr ⟨F.val,F.property.resolve_left hb⟩
  left_inv F := by
    cases F with
    | inl f => simp [f.2]
    | inr f =>
      have h : f.1.f.b ≠ 0 := by
        intro hb
        apply f.1.f.a_ne (f.1.disc.symm ▸ hn)
        rw [f.2,hb,mul_zero]
      simp [h]
  right_inv F := by
    by_cases h : F.val.f.b = 0 <;> simp [h]

private lemma diagPrim (x y : ℤ) : (Form.mk x 0 y).prim ↔ IsCoprime x y := by
  constructor
  · rintro ⟨i,j,k,h⟩
    exact ⟨i,k, by simpa [mul_comm] using h⟩
  · rintro ⟨i,k,h⟩
    exact ⟨i,0,k,by simpa [mul_comm] using h⟩

private def diagFactor : Diagonal D ≃ Factors D D where
  toFun
    | ⟨⟨⟨x,_,y⟩,hd,hp,hs⟩,hb⟩ => by
      change _ = 0 at hb
      cases hb
      exact ⟨(x,-y), by simpa [Form.disc] using hd, ((diagPrim x y).mp hp).neg_right, hs⟩
  invFun z := ⟨⟨⟨z.val.1,0,-z.val.2⟩,by simpa [Form.disc] using z.property.1,
    (diagPrim _ _).mpr z.property.2.1.neg_right,z.property.2.2⟩, rfl⟩
  left_inv F := by
    obtain ⟨⟨⟨x,b,y⟩,_,_,_⟩,hb⟩ := F
    change b = 0 at hb
    subst b
    simp
  right_inv z := by
    obtain ⟨⟨x,y⟩,_⟩ := z
    simp

private lemma halfPrim (b c : ℤ) :
    (Form.mk (2*b) b c).prim ↔ IsCoprime (2*b) c := by
  constructor
  · rintro ⟨i,j,k,h⟩
    change 2*b*i+2*b*j+c*k=1 at h
    exact ⟨i+j,k,by linear_combination h⟩
  · rintro ⟨i,k,h⟩
    exact ⟨i,0,k,by simpa [mul_comm] using h⟩

private lemma copTwo {x : ℤ} : IsCoprime 2 x ↔ x%2=1 := by
  have hp : Prime (2:ℤ) := by exact_mod_cast Nat.prime_iff_prime_int.mp Nat.prime_two
  rw [hp.coprime_iff_not_dvd]
  omega

private lemma halfData (F : Half D) :
    F.1.f.b*(F.1.f.b-2*F.1.f.c)=D ∧ IsCoprime (2*F.1.f.b) F.1.f.c ∧
      (D < 0 → 0 < F.1.f.b) := by
  obtain ⟨⟨⟨a,b,c⟩,hd,hp,hs⟩,he⟩ := F
  change a = 2*b at he
  subst a
  change b*(b-2*c)=D ∧ IsCoprime (2*b) c ∧ (D < 0 → 0 < b)
  change b^2-2*b*c=D at hd
  refine ⟨by linear_combination hd,(halfPrim b c).mp hp,?_⟩
  change D < 0 → 0 < 2*b at hs
  omega

private lemma halfParity {b c : ℤ} (hp : IsCoprime (2*b) c)
    (hd : b*(b-2*c)=D) : (b%2=1 ∧ D%4=3) ∨ (b%2=0 ∧ 8 ∣ D) := by
  have hc := copTwo.mp hp.of_mul_left_left
  obtain ⟨k,hk⟩ : 2 ∣ c - 1 := by omega
  have hh : D = b^2 - 2*b - 4*b*k := by linear_combination -hd - 2*b*hk
  have hu : D%4 = (b^2 - 2*b)%4 := by
    rw [hh, mul_assoc 4 b k]
    omega
  rcases show b%2=1 ∨ b%2=0 by omega with hb|hb
  · left
    have := Int.sq_emod_four b
    omega
  · right
    refine ⟨hb,?_⟩
    obtain ⟨l,rfl⟩ : 2 ∣ b := by omega
    have hh' : 2 ∣ l*(l-c) := by
      rw [Int.dvd_iff_emod_eq_zero,Int.mul_emod]
      rcases show l%2=0 ∨ (l-c)%2=0 by omega with h|h <;> simp [h]
    obtain ⟨m,hm⟩ := hh'
    exact ⟨m, by linear_combination -hd + 4*hm⟩

private lemma halfExt {F G : Half D} (hb : F.1.f.b = G.1.f.b)
    (hc : F.1.f.c = G.1.f.c) : F = G :=
  Subtype.ext (Primitive.ext (Form.ext (by rw [F.2,G.2,hb]) hb hc))

private lemma oddInverse {x y : ℤ} (h : (x*y)%4=3) :
    2 ∣ x-y ∧ (x-y)/2%2=1 := by
  rw [Int.mul_emod] at h
  rcases show x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 by omega with hx|hx|hx|hx <;>
    rw [hx] at h <;> omega

private def oddFactor (hD : D%4=3) : Half D ≃ Factors D D where
  toFun F := by
    refine ⟨(F.1.f.b,F.1.f.b-2*F.1.f.c),(halfData F).1,?_,(halfData F).2.2⟩
    obtain ⟨hd,hp,hs⟩ := halfData F
    have hb : F.1.f.b%2=1 := by have := halfParity hp hd; omega
    have he := ((copTwo.mpr hb).symm.mul_right hp.of_mul_left_right).neg_right
    simpa [sub_eq_neg_add] using he.add_mul_right_right 1
  invFun z := by
    let x := z.val.1
    let y := z.val.2
    let c := (x-y)/2
    have hd : x*y=D := z.property.1
    have hp : IsCoprime x y := z.property.2.1
    have hs : D<0 → 0<x := z.property.2.2
    have ho := oddInverse (hd ▸ hD : (x*y)%4=3)
    have hy : x-2*c=y := by unfold c; omega
    have hu : IsCoprime x (2*c) := by
      rw [show 2*c = -y + 1*x by omega]
      exact hp.neg_right.add_mul_right_right 1
    refine ⟨⟨⟨2*x,x,c⟩,?_,(halfPrim x c).mpr ((copTwo.mpr ho.2).mul_left hu.of_mul_right_right),
      by change D < 0 → 0 < 2*x; omega⟩,rfl⟩
    change x^2-2*x*c=D
    linear_combination hd + x*hy
  left_inv F := by
    apply halfExt
    · rfl
    · change (F.1.f.b-(F.1.f.b-2*F.1.f.c))/2=F.1.f.c
      omega
  right_inv z := by
    obtain ⟨⟨x,y⟩,hd,_⟩ := z
    change x*y=D at hd
    have := oddInverse (hd ▸ hD : (x*y)%4=3)
    exact Subtype.ext (Prod.ext rfl (show x-2*((x-y)/2)=y by omega))

private lemma evenInverse {x y : ℤ} (h : 2 ∣ x*y) (hc : IsCoprime x y) :
    (x-y)%2=1 := by
  have hp : Prime (2:ℤ) := by exact_mod_cast Nat.prime_iff_prime_int.mp Nat.prime_two
  have hxy : ¬(2 ∣ x ∧ 2 ∣ y) := by
    rintro ⟨hx,hy⟩
    exact hp.not_dvd_one (by
      obtain ⟨a,b,hab⟩ := hc
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _))
  have := hp.dvd_or_dvd h
  omega

private def evenFactor (hD : 8 ∣ D) : Half D ≃ Factors D (D/4) where
  toFun F := by
    let b := F.1.f.b
    let c := F.1.f.c
    refine ⟨(b/2,b/2-c),?_⟩
    have hp : IsCoprime (2*b) c := (halfData F).2.1
    have hd : b*(b-2*c)=D := (halfData F).1
    have hs : D<0 → 0<b := (halfData F).2.2
    have hb : b=2*(b/2) := by have := halfParity hp hd; omega
    have hu : IsCoprime (b/2) c := by
      rw [hb] at hp
      exact hp.of_mul_left_right.of_mul_left_right
    refine ⟨?_,?_,?_⟩
    · change b/2*(b/2-c) = D/4
      have he : 4*(b/2*(b/2-c))=D := by
        rw [hb] at hd
        linear_combination hd
      omega
    · simpa [sub_eq_neg_add] using hu.neg_right.add_mul_right_right 1
    · change D<0 → 0<b/2
      omega
  invFun z := by
    let x := z.val.1
    let y := z.val.2
    have hd : x*y=D/4 := z.property.1
    have hp : IsCoprime x y := z.property.2.1
    have hs : D<0 → 0<x := z.property.2.2
    have hc := copTwo.mpr (evenInverse (by omega : 2 ∣ x*y) hp)
    have hu : IsCoprime x (x-y) := by
      simpa [sub_eq_neg_add] using hp.neg_right.add_mul_right_right 1
    refine ⟨⟨⟨2*(2*x),2*x,x-y⟩,?_,(halfPrim _ _).mpr (hc.mul_left (hc.mul_left hu)),
      by change D < 0 → 0 < 2*(2*x); omega⟩,rfl⟩
    change (2*x)^2 -2*(2*x)*(x-y)=D
    have he : 4*(x*y)=D := by omega
    linear_combination he
  left_inv F := by
    have := halfParity (halfData F).2.1 (halfData F).1
    apply halfExt
    · change 2*(F.1.f.b/2) = F.1.f.b
      omega
    · change F.1.f.b/2-(F.1.f.b/2-F.1.f.c)=F.1.f.c
      omega
  right_inv z := by
    obtain ⟨⟨x,y⟩,_⟩ := z
    exact Subtype.ext (Prod.ext (show 2*x/2=x by omega) (show 2*x/2-(x-y)=y by omega))

private def orient (hd : D ≠ 0) (_hn : N ≠ 0) (z : Factors D N) :
    Fin (if 0 < D then 2 else 1) × Unitary N.natAbs := by
  refine ⟨⟨if z.val.1 < 0 then 1 else 0,?_⟩,
    ⟨(z.val.1.natAbs,z.val.2.natAbs),?_,?_⟩⟩
  · have := z.property.2.2
    split_ifs <;> omega
  · exact (Int.natAbs_mul ..).symm.trans (congrArg Int.natAbs z.property.1)
  · have h := Int.isCoprime_iff_gcd_eq_one.mp z.property.2.1
    exact h

private lemma oriented (hd : D ≠ 0) (hn : N ≠ 0) :
    Function.Bijective (orient hd hn) := by
  constructor
  · rintro ⟨⟨x,y⟩,ha,_⟩ ⟨⟨x',y'⟩,hb,_⟩ h
    have h₁ := congrArg (fun z => z.1.val) h
    have h₂ := congrArg (fun z => z.2.val.1) h
    change (if x < 0 then (1:ℕ) else 0) = (if x' < 0 then 1 else 0) at h₁
    change x.natAbs = x'.natAbs at h₂
    have he : x=x' := by split_ifs at h₁ <;> omega
    subst x'
    change x*y=N at ha
    have hx := left_ne_zero_of_mul (ha.trans_ne hn)
    exact Subtype.ext (Prod.ext rfl (mul_left_cancel₀ hx (ha.trans hb.symm)))
  · rintro ⟨⟨i,hi⟩,⟨⟨a,b⟩,hab,hcop⟩⟩
    change a*b=N.natAbs at hab
    change a.Coprime b at hcop
    have hpos : 0 < a := Nat.pos_of_ne_zero (left_ne_zero_of_mul
      (hab.trans_ne (show N.natAbs ≠ 0 by omega)))
    let x : ℤ := if i=0 then a else -(a:ℤ)
    have hx : x.natAbs = a := by unfold x; split <;> simp
    have hs : D<0 → 0<x := by unfold x; split_ifs at hi ⊢ <;> omega
    have hint : (a:ℤ)*b = (N.natAbs:ℤ) := by exact_mod_cast hab
    obtain ⟨y,hy,hxy⟩ : ∃ y : ℤ, y.natAbs=b ∧ x*y=N := by
      unfold x
      split <;> rcases Int.natAbs_eq N with h|h
      · exact ⟨b,by simp,hint.trans h.symm⟩
      · exact ⟨-(b:ℤ),by simp,by rw [mul_neg,hint,← h]⟩
      · exact ⟨-(b:ℤ),by simp,by rw [neg_mul_neg,hint,← h]⟩
      · exact ⟨b,by simp,by rw [neg_mul,hint,← h]⟩
    have hc : IsCoprime x y := by
      rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def,hx,hy]
      exact hcop
    refine ⟨⟨(x,y),hxy,hc,hs⟩,Prod.ext (Fin.ext ?_) (Subtype.ext (Prod.ext hx hy))⟩
    change (if x < 0 then 1 else 0) = i
    unfold x
    split_ifs at hi ⊢ <;> omega

private theorem factorsFinite (hd : D ≠ 0) (hn : N ≠ 0) : Finite (Factors D N) := by
  have : Finite (Unitary N.natAbs) := unitary_finite (by omega)
  exact Finite.of_injective _ (oriented hd hn).1

private theorem factorsCount (hd : D ≠ 0) (hn : N ≠ 0) :
    Nat.card (Factors D N) = (if 0 < D then 2 else 1) * 2 ^ N.natAbs.primeFactors.card := by
  rw [Nat.card_congr (Equiv.ofBijective _ (oriented hd hn)),Nat.card_prod,
    Nat.card_fin,unitary_card (by omega)]

private theorem twoPart (hd : D ≠ 0) (h : 8 ∣ D) :
    (D/4).natAbs.primeFactors = D.natAbs.primeFactors := by
  have he : D.natAbs = 4*(D/4).natAbs := by omega
  have h2 : 2 ∣ (D/4).natAbs := by omega
  have hn : (D/4).natAbs ≠ 0 := by omega
  conv_rhs => rw [he, Nat.primeFactors_mul (by decide) hn]
  have h4 : Nat.primeFactors 4 = {2} := Nat.primeFactors_prime_pow
    (by decide : (2:ℕ) ≠ 0) Nat.prime_two
  rw [h4,Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn⟩))]

private theorem noHalf (h : ¬(D%4=3 ∨ 8∣D)) : IsEmpty (Half D) := by
  refine ⟨fun F => ?_⟩
  have := halfParity (halfData F).2.1 (halfData F).1
  omega

private theorem halfFinite (hd : D ≠ 0) : Finite (Half D) := by
  by_cases h : D%4=3 ∨ 8∣D
  · rcases h with h|h
    · have := factorsFinite hd hd
      exact Finite.of_equiv _ (oddFactor h).symm
    · have := factorsFinite hd (by omega : D/4 ≠ 0)
      exact Finite.of_equiv _ (evenFactor h).symm
  · have := noHalf h
    infer_instance

private theorem halfCard (hd : D ≠ 0) (h : D%4=3 ∨ 8∣D) :
    Nat.card (Half D) = Nat.card (Factors D D) := by
  rcases h with h|h
  · exact Nat.card_congr (oddFactor h)
  · rw [Nat.card_congr (evenFactor h),factorsCount hd (by omega : D/4 ≠ 0),
      twoPart hd h,factorsCount hd hd]

private theorem nonzero (hn : ∀ z : ℤ, z^2 ≠ D) : D ≠ 0 := by
  have h := hn 0
  norm_num at h
  exact fun he => h he.symm

private theorem diagonalFinite (hd : D ≠ 0) : Finite (Diagonal D) := by
  have := factorsFinite hd hd
  exact Finite.of_equiv _ diagFactor.symm

instance normal_finite [h : Fact (∀ z : ℤ, z^2 ≠ D)] : Finite (Normal D) := by
  have := diagonalFinite (nonzero h.out)
  have := halfFinite (nonzero h.out)
  exact Finite.of_equiv _ (splitLabels h.out)

/-- Number of normalized marked forms. For D divisible by 8 or D ≡ 3
modulo 4 the second mirror doubles the number of labels. -/
theorem normal_count (hn : ∀ z : ℤ, z^2 ≠ D) :
    Nat.card (Normal D) = (if 0 < D then 2 else 1) * 2 ^ D.natAbs.primeFactors.card *
      (if D%4=3 ∨ 8∣D then 2 else 1) := by
  have hd := nonzero hn
  have := diagonalFinite hd
  have := halfFinite hd
  rw [← Nat.card_congr (splitLabels hn), Nat.card_sum, Nat.card_congr diagFactor]
  split_ifs with hpos h h
  · rw [halfCard hd h, factorsCount hd hd, ite_eq_left hpos, mul_two]
  · have := noHalf h
    simp [factorsCount hd hd, hpos]
  · rw [halfCard hd h, factorsCount hd hd, ite_eq_right hpos, mul_two]
  · have := noHalf h
    simp [factorsCount hd hd,hpos]

theorem normal_count_signed {p : ℕ} (hp : p.Prime) (hs : D=(p:ℤ) ∨ D = -(p:ℤ))
    (h4 : D%4=1) : Nat.card (Normal D) = (if 0<D then 4 else 2) := by
  have he : D.natAbs=p := by omega
  have hn : ∀ z : ℤ, z^2 ≠ D := by
    intro z hz
    have hz' : z.natAbs ^ 2 = p := by rw [← Int.natAbs_pow,hz,he]
    exact hp.prime.not_isSquare ((isSquare_iff_exists_sq _).mpr ⟨_,hz'.symm⟩)
  rw [normal_count hn,he,hp.primeFactors,Finset.card_singleton,
    ite_eq_right (by omega : ¬(D%4=3 ∨ 8∣D))]
  split <;> decide

theorem normal_count_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (h4 : (p:ℤ)*q % 4=1) : Nat.card (Normal ((p:ℤ)*q)) = 8 := by
  have hcp := (Nat.coprime_primes hp hq).mpr hne
  have hpos : 0 < (p:ℤ)*q := by exact_mod_cast Nat.mul_pos hp.pos hq.pos
  have he : ((p:ℤ)*q).natAbs=p*q := by rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  have hn : ∀ z : ℤ, z^2 ≠ (p:ℤ)*q := by
    intro z hz
    have hz' : z.natAbs ^ 2 = p*q := by rw [← Int.natAbs_pow,hz,he]
    apply hp.prime.not_isSquare
    rw [isSquare_iff_exists_sq]
    apply exists_eq_pow_of_mul_eq_pow _ hz'.symm
    rw [gcd_eq_nat_gcd,hcp.gcd_eq_one]
    exact isUnit_one
  rw [normal_count hn,he,Nat.primeFactors_mul hp.ne_zero hq.ne_zero,
    Finset.card_union_of_disjoint hcp.disjoint_primeFactors,hp.primeFactors,hq.primeFactors,
    Finset.card_singleton,Finset.card_singleton,ite_eq_left hpos,
    ite_eq_right (by omega : ¬((p:ℤ)*q%4=3 ∨ 8∣(p:ℤ)*q))]
  decide

end GaussSecond.ClassicalProof
