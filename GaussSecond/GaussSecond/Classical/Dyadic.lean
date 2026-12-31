import GaussSecond.Classical.Values
import GaussSecond.Classical.Ambiguous

/-!
# Characters at 2 and the three necessary congruences of art. 262

The odd residue classes modulo eight form a group of order four. Each
nontrivial character has kernel {1,t} for t equal to 3, 5 or 7. The
determinant determines which signs are constant on represented odd values.
The actual class group and art. 261 then force the principal sign for
determinants −1, 2 and −2, even when the represented modulus is composite.
-/

noncomputable section
namespace GaussSecond.ClassicalProof

variable {D t : ℤ}

/-- Permissible individual characters at 2. For D divisible by 8 the
third choice is the product of the other two. -/
def Dyadic (D t : ℤ) : Prop :=
  (t=5 ∧ (D%4=0 ∨ D%4=3)) ∨ (t=7 ∧ (D%8=0 ∨ D%8=2)) ∨ (t=3 ∧ (D%8=0 ∨ D%8=6))

def dyadicSign (t n : ℤ) : ℤ := if n%8=1 ∨ n%8=t then 1 else -1

private theorem odd_residues {n : ℤ} (hn : ¬2 ∣ n) :
    n%8=1 ∨ n%8=3 ∨ n%8=5 ∨ n%8=7 := by omega

private theorem sign_mul (ht : Dyadic D t) {x y : ℤ} (hx : ¬2 ∣ x) (hy : ¬2 ∣ y) :
    dyadicSign t (x*y) = dyadicSign t x * dyadicSign t y := by
  unfold dyadicSign
  rw [Int.mul_emod]
  rcases ht with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;>
    rcases odd_residues hx with h|h|h|h <;>
    rcases odd_residues hy with k|k|k|k <;>
    rw [h,k] <;> decide

private theorem sign_square (t n : ℤ) : dyadicSign t n * dyadicSign t n = 1 := by
  unfold dyadicSign
  split <;> decide

private theorem square_eight (z : ℤ) : z^2%8 = 0 ∨ z^2%8 = 1 ∨ z^2%8 = 4 := by
  rw [sq, Int.mul_emod]
  rcases show z%8=0 ∨ z%8=1 ∨ z%8=2 ∨ z%8=3 ∨ z%8=4 ∨ z%8=5 ∨ z%8=6 ∨ z%8=7
    by omega with h|h|h|h|h|h|h|h <;> rw [h] <;> decide

/-- An odd norm belongs to the kernel. -/
private theorem kernel (ht : Dyadic D t) (x y : ℤ) (ho : ¬2 ∣ x^2-D*y^2) :
    dyadicSign t (x^2-D*y^2) = 1 := by
  unfold dyadicSign
  apply ite_eq_left
  rcases ht with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · have hx := Int.sq_emod_four x
    have hy := Int.sq_emod_four y
    have hm := Int.mul_emod D (y^2) 4
    rw [hy] at hm
    rcases h with h|h <;> rcases show y%2=0 ∨ y%2=1 by omega with k|k <;>
      rw [h,k] at hm <;> omega
  · have hx := square_eight x
    have hy := square_eight y
    have hm := Int.mul_emod D (y^2) 8
    rcases h with h|h <;> rw [h] at hm <;> omega
  · have hx := square_eight x
    have hy := square_eight y
    have hm := Int.mul_emod D (y^2) 8
    rcases h with h|h <;> rw [h] at hm <;> omega

private theorem odd_lead_exists (x : Classes D) :
    ∃ F : Primitive D, cls F = x ∧ ¬2 ∣ F.f.a := by
  obtain ⟨G,rfl⟩ := cls_surj D x
  obtain ⟨F,h,hc⟩ := G.avoid (by decide : (2:ℤ) ≠ 0)
  exact ⟨F,cls_eq.mpr h.symm,Int.prime_two.coprime_iff_not_dvd.mp hc.symm⟩

private def signAt (t : ℤ) (x : Classes D) : ℤ :=
  dyadicSign t (odd_lead_exists x).choose.f.a

private theorem sign_value (ht : Dyadic D t) (F : Primitive D) (x y : ℤ)
    (hu : ¬2 ∣ evalForm F.f.a F.f.b F.f.c x y) :
    signAt t (cls F) = dyadicSign t (evalForm F.f.a F.f.b F.f.c x y) := by
  let G := (odd_lead_exists (cls F)).choose
  have hg : cls G = cls F ∧ ¬2 ∣ G.f.a := (odd_lead_exists (cls F)).choose_spec
  obtain ⟨m,_,he⟩ := cls_eq.mp hg.1.symm
  have hl : evalForm F.f.a F.f.b F.f.c m.r m.t = G.f.a := congrArg Form.a he
  let n := evalForm F.f.a F.f.b F.f.c x y
  have ho : ¬2 ∣ G.f.a * n := fun h => (Int.prime_two.dvd_or_dvd h).elim hg.2 hu
  have hh : dyadicSign t (G.f.a * n) = 1 := by
    have hd : F.f.b^2 - F.f.a*F.f.c = D := F.disc
    unfold n at ho ⊢
    rw [← hl,eval_product,hd] at ho ⊢
    exact kernel ht _ _ ho
  rw [sign_mul ht hg.2 hu] at hh
  change dyadicSign t G.f.a = dyadicSign t n
  calc
    _ = dyadicSign t G.f.a * (dyadicSign t n * dyadicSign t n) := by
      rw [sign_square,mul_one]
    _ = _ := by rw [← mul_assoc,hh,one_mul]

private theorem sign_lead (ht : Dyadic D t) (F : Primitive D) {f : Form}
    (h : F.f.Proper f) (hu : ¬2 ∣ f.a) :
    signAt t (cls F) = dyadicSign t f.a := by
  obtain ⟨m,_,rfl⟩ := h
  exact sign_value ht F m.r m.t hu

variable [hD : Fact (∀ z : ℤ, z^2 ≠ D)]

private theorem signAt_mul (ht : Dyadic D t) (x y : Classes D) :
    signAt t (x*y) = signAt t x * signAt t y := by
  obtain ⟨F,rfl⟩ := cls_surj D x
  obtain ⟨G,rfl⟩ := cls_surj D y
  obtain ⟨a,b,A,k,hf,hg,hc,hcop,H,he⟩ := concordant hD.out F G
  have hu : ¬ (2:ℤ) ∣ a*A :=
    Int.prime_two.coprime_iff_not_dvd.mp
      (hcop.of_isCoprime_of_dvd_right (dvd_mul_right 2 D)).symm
  have ha : ¬2 ∣ a := fun h => hu (h.mul_right _)
  have hA : ¬2 ∣ A := fun h => hu (h.mul_left _)
  have hh : H.f.Proper ⟨a*A,b,k⟩ := by rw [← he]
  rw [cls_mul F G H hf hg hc he, sign_lead ht H hh hu,
    sign_lead ht F hf ha, sign_lead ht G hg hA]
  exact sign_mul ht ha hA

/-- Individual genus character at 2, for any admissible choice of kernel. -/
def dyadicCharacter (ht : Dyadic D t) : Classes D →* ℤˣ where
  toFun x := ⟨signAt t x, signAt t x, sign_square _ _, sign_square _ _⟩
  map_one' := by
    apply Units.ext
    change signAt t (1 : Classes D) = 1
    exact (sign_lead ht (principal D) (Form.Proper.refl _) Int.prime_two.not_dvd_one).trans
      (by simp [principal,dyadicSign])
  map_mul' x y := Units.ext (signAt_mul ht x y)

theorem dyadicCharacter_value (ht : Dyadic D t) (F : Primitive D) (x y : ℤ)
    (hu : ¬2 ∣ evalForm F.f.a F.f.b F.f.c x y) :
    (↑(dyadicCharacter ht (cls F)) : ℤ) = dyadicSign t (evalForm F.f.a F.f.b F.f.c x y) :=
  sign_value ht F x y hu

theorem dyadicCharacter_sq (ht : Dyadic D t) (x : Classes D) :
    dyadicCharacter ht x ^ 2 = 1 := by
  rw [sq]
  exact Units.ext (sign_square _ _)

private theorem small_sign (ht : Dyadic D t) (hcnt : characterCount D = 2)
    {M : ℕ} (ho : M%2=1) (hc : IsCoprime (M:ℤ) D) (h : IsSquare (D : ZMod M)) :
    (M:ℤ)%8=1 ∨ (M:ℤ)%8=t := by
  obtain ⟨b,hb⟩ := root_int h
  obtain ⟨F,hF⟩ := of_root (by omega) hc hb
  have hl := genus_limit (dyadicCharacter ht) (dyadicCharacter_sq ht)
  rw [hcnt] at hl
  have htr := trivial_of_limit (dyadicCharacter ht) (by omega) (cls F)
  have hval : (↑(dyadicCharacter ht (cls F)) : ℤ) = dyadicSign t M := by
    rw [← hF]
    exact sign_lead ht F (Form.Proper.refl _) (by rw [hF]; omega)
  rw [htr,Units.val_one] at hval
  unfold dyadicSign at hval
  split at hval
  · assumption
  · contradiction

/-- I. Odd moduli admitting −1 as a square are 1 modulo 4. -/
theorem minus_one_congruence {M : ℕ} (ho : M%2=1) (h : IsSquare (-1 : ZMod M)) :
    M%4=1 := by
  have : Fact (∀ z : ℤ, z^2 ≠ -1) :=
    ⟨fun z => ne_of_gt (lt_of_lt_of_le (by decide : (-1:ℤ)<0) (sq_nonneg z))⟩
  have hcnt : characterCount (-1) = 2 := by norm_num [characterCount]
  have he := small_sign (D := -1) (t := 5) (by unfold Dyadic; decide) hcnt ho
    ⟨0,-1,by ring⟩ (by simpa using h)
  omega

private theorem cop_two {M : ℕ} (ho : M%2=1) : IsCoprime (M:ℤ) 2 :=
  (Int.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬(2:ℤ) ∣ M)).symm

/-- IV. Odd moduli admitting 2 as a square are 1 or 7 modulo 8. -/
theorem two_congruence {M : ℕ} (ho : M%2=1) (h : IsSquare (2 : ZMod M)) :
    M%8=1 ∨ M%8=7 := by
  have : Fact (∀ z : ℤ, z^2 ≠ 2) :=
    ⟨signed_nonsquare Nat.prime_two (.inl rfl)⟩
  have hcnt : characterCount 2 = 2 := by
    norm_num [characterCount,Nat.prime_two.primeFactors]
  have he := small_sign (D := 2) (t := 7) (by unfold Dyadic; decide) hcnt ho
    (cop_two ho) (by simpa using h)
  omega

/-- V. Odd moduli admitting −2 as a square are 1 or 3 modulo 8. -/
theorem minus_two_congruence {M : ℕ} (ho : M%2=1) (h : IsSquare (-2 : ZMod M)) :
    M%8=1 ∨ M%8=3 := by
  have : Fact (∀ z : ℤ, z^2 ≠ -2) :=
    ⟨signed_nonsquare Nat.prime_two (.inr rfl)⟩
  have hcnt : characterCount (-2) = 2 := by
    norm_num [characterCount,Nat.prime_two.primeFactors]
  have he := small_sign (D := -2) (t := 3) (by unfold Dyadic; decide) hcnt ho
    (cop_two ho).neg_right (by simpa using h)
  omega

end GaussSecond.ClassicalProof
