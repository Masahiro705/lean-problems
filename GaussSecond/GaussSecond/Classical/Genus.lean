import GaussSecond.Classical.Group

/-!
# Individual characters of the proper class group

Take a value prime to a ramified prime p. The determinant identity of
art. 229 makes its Legendre symbol independent of the value and the
representative. Concordant forms then make this symbol multiplicative.
-/

noncomputable section
namespace GaussSecond.ClassicalProof

variable {D : ℤ} {p : ℕ} [Fact p.Prime]

private theorem good_exists (p : ℕ) [Fact p.Prime] (x : Classes D) :
    ∃ F : Primitive D, cls F = x ∧ ¬(p:ℤ) ∣ F.f.a := by
  obtain ⟨G,rfl⟩ := cls_surj D x
  have hP := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  obtain ⟨F,h,hc⟩ := G.avoid hP.ne_zero
  exact ⟨F,cls_eq.mpr h.symm,hP.coprime_iff_not_dvd.mp hc.symm⟩

private def symbol (p : ℕ) [Fact p.Prime] (x : Classes D) :=
  legendreSym p (good_exists p x).choose.f.a

private theorem symbol_square (p : ℕ) [Fact p.Prime] (x : Classes D) :
    symbol p x * symbol p x = 1 := by
  rw [← sq]
  exact legendreSym.sq_one p
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr (good_exists p x).choose_spec.2)

private theorem symbol_value (hp : (p:ℤ) ∣ D) (F : Primitive D) (x y : ℤ)
    (hu : ¬(p:ℤ) ∣ evalForm F.f.a F.f.b F.f.c x y) :
    symbol p (cls F) = legendreSym p (evalForm F.f.a F.f.b F.f.c x y) := by
  let G := (good_exists p (cls F)).choose
  have hg : cls G = cls F ∧ ¬(p:ℤ) ∣ G.f.a := (good_exists p (cls F)).choose_spec
  obtain ⟨m,_,he⟩ := cls_eq.mp hg.1.symm
  have hl : evalForm F.f.a F.f.b F.f.c m.r m.t = G.f.a := congrArg Form.a he
  have hc : (p:ℤ) ∣ F.f.disc := F.disc.symm ▸ hp
  change legendreSym p G.f.a = _
  rw [← hl]
  exact same_character hc (hl.symm ▸ hg.2) hu

private theorem symbol_lead (hp : (p:ℤ) ∣ D) (F : Primitive D) {f : Form}
    (h : F.f.Proper f) (hu : ¬(p:ℤ) ∣ f.a) :
    symbol p (cls F) = legendreSym p f.a := by
  obtain ⟨m,_,rfl⟩ := h
  exact symbol_value hp F m.r m.t hu

variable [hD : Fact (∀ z : ℤ, z^2 ≠ D)]

private theorem symbol_mul (hp : (p:ℤ) ∣ D) (x y : Classes D) :
    symbol p (x*y) = symbol p x * symbol p y := by
  obtain ⟨F,rfl⟩ := cls_surj D x
  obtain ⟨G,rfl⟩ := cls_surj D y
  obtain ⟨a,b,A,k,hf,hg,hc,hcop,H,he⟩ := concordant hD.out F G
  have hP := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  have hu : ¬(p:ℤ) ∣ a*A :=
    hP.coprime_iff_not_dvd.mp (hcop.of_isCoprime_of_dvd_right (dvd_mul_of_dvd_right hp 2)).symm
  have hh : H.f.Proper ⟨a*A,b,k⟩ := by rw [← he]
  rw [cls_mul F G H hf hg hc he, symbol_lead hp H hh hu,
    symbol_lead hp F hf (fun h => hu (h.mul_right _)),
    symbol_lead hp G hg (fun h => hu (h.mul_left _))]
  exact legendreSym.mul p a A

/-- The individual character at p, as a homomorphism on proper classes. -/
def character (p : ℕ) [Fact p.Prime] (hp : (p:ℤ) ∣ D) : Classes D →* ℤˣ where
  toFun x := ⟨symbol p x, symbol p x, symbol_square p x, symbol_square p x⟩
  map_one' := by
    apply Units.ext
    change symbol p (1 : Classes D) = 1
    have hP := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
    exact (symbol_lead hp (principal D) (Form.Proper.refl _) hP.not_dvd_one).trans
      (legendreSym.at_one p)
  map_mul' x y := Units.ext (symbol_mul hp x y)

/-- Either axis, or any other value prime to p, recovers the same character. -/
theorem character_value (hp : (p:ℤ) ∣ D) (F : Primitive D) (x y : ℤ)
    (hu : ¬(p:ℤ) ∣ evalForm F.f.a F.f.b F.f.c x y) :
    (↑(character p hp (cls F)) : ℤ) = legendreSym p (evalForm F.f.a F.f.b F.f.c x y) :=
  symbol_value hp F x y hu

theorem character_sq (hp : (p:ℤ) ∣ D) (x : Classes D) : character p hp x ^ 2 = 1 := by
  rw [sq]
  exact Units.ext (symbol_square p x)

end GaussSecond.ClassicalProof
