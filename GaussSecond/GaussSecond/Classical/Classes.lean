import GaussSecond.Classical.Normal
import GaussSecond.Classical.Reflection

/-!
# Proper classes of primitive forms

Equivalence always uses determinant +1. Conjugating the middle coefficient
uses determinant −1, so it preserves the class precisely when the form
has an improper automorphism.
-/

namespace GaussSecond.ClassicalProof

def properSetoid (D : ℤ) : Setoid (Primitive D) where
  r F G := F.f.Proper G.f
  iseqv := ⟨fun F => Form.Proper.refl F.f, Form.Proper.symm,
    Form.Proper.trans⟩

/-- Proper classes, with the positive definite convention for negative D. -/
def Classes (D : ℤ) := Quotient (properSetoid D)

variable {D : ℤ}

def cls (F : Primitive D) : Classes D := Quotient.mk (properSetoid D) F

theorem cls_eq {F G : Primitive D} : cls F = cls G ↔ F.f.Proper G.f :=
  ⟨fun h => Quotient.exact (s := properSetoid D) h,
   fun h => Quotient.sound (s := properSetoid D) h⟩

theorem cls_surj (D : ℤ) : Function.Surjective (@cls D) :=
  fun q => Quotient.exists_rep (s := properSetoid D) q

/-- Reduction forces a repeated class in any infinite sequence. -/
instance [Fact (∀ z : ℤ, z^2 ≠ D)] : Finite (Classes D) := by
  apply not_infinite_iff_finite.mp
  intro h
  let e := Infinite.natEmbedding (Classes D)
  choose F hF using fun i => cls_surj D (e i)
  obtain ⟨i,j,hij,r,s,t,u,hd,ha,hb,hc⟩ := reduction_pigeonhole D Fact.out
    (fun n => (F n).f.a) (fun n => (F n).f.b) (fun n => (F n).f.c) (fun n => (F n).disc)
  have he : cls (F i) = cls (F j) :=
    cls_eq.mpr ⟨⟨r,s,t,u⟩,hd,Form.ext ha hb hc⟩
  rw [hF,hF] at he
  exact hij.ne (e.injective he)

def principal (D : ℤ) : Primitive D where
  f := ⟨1,0,-D⟩
  disc := by simp [Form.disc]
  prim := ⟨1,0,0,by simp⟩
  pos := fun _ => by change (0 : ℤ) < 1; decide

def conjugate (F : Primitive D) : Primitive D where
  f := ⟨F.f.a,-F.f.b,F.f.c⟩
  disc := by simpa [Form.disc] using F.disc
  prim := by
    obtain ⟨i,j,k,h⟩ := F.prim
    exact ⟨i,-j,k,by simpa using h⟩
  pos := F.pos

/-- Gauss's criterion for an ambiguous class. -/
theorem ambiguous_iff (F : Primitive D) :
    cls F = cls (conjugate F) ↔ ∃ R : M, R.det = -1 ∧ F.f.act R = F.f := by
  have hd : (mirror 0).det = -1 := by decide
  have hc : F.f.act (mirror 0) = (conjugate F).f := by
    simp [Form.act,mirror,conjugate]
  have hm : mirror 0 * mirror 0 = 1 := by decide
  rw [cls_eq]
  constructor
  · rintro ⟨P,hP,he⟩
    exact ⟨P * mirror 0,by simp [hd,hP],by
      rw [Form.act_mul, he, ← hc, ← Form.act_mul, hm, Form.act_one]⟩
  · rintro ⟨R,hR,he⟩
    exact ⟨R * mirror 0,by simp [hd,hR],by rw [Form.act_mul,he,hc]⟩

end GaussSecond.ClassicalProof
