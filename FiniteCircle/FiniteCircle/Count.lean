import FiniteCircle.Representatives
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

namespace FiniteCircle

/-- One code per strict winding, plus a sign and an even seed at saturation. -/
abbrev Codes (L B : ℤ) :=
  {k : ℤ // -L < B*k ∧ B*k<L} ⊕ ({s : Bool // B ∣ L} × {a : Crown B // a.val%2=0})

def sign (s : Bool) : ℤ := if s then 1 else -1
theorem sign_cases (s : Bool) : sign s=1 ∨ sign s= -1 := by cases s <;> simp [sign]
theorem sign_injective : Function.Injective sign := by intro a b h; cases a <;> cases b <;> simp_all [sign]

variable {L B : ℤ} (hL : 0<L) (hB : 4≤B) (heL : L%2=0) (heB : B%2=0)

def codeMap : Codes L B → (Crown L →o Crown B)
  | .inl k => mapOfIncrement hL hB heL heB (B*k.val) (dvd_mul_right B k.val) (by have := k.property; omega)
  | .inr sa => mapOfSeed hL hB heL heB (sign sa.1.val) sa.2.val.val
    (sign_cases _) sa.2.property sa.1.property

def codeIncrement : Codes L B → ℤ
  | .inl k => B*k.val
  | .inr sa => sign sa.1.val*L

theorem codeMap_increment (c : Codes L B) :
    increment hL (codeMap hL hB heL heB c)=codeIncrement c := by
  cases c with
  | inl k => exact mapOfIncrement_increment hL hB heL heB _ _ (by have := k.property; omega)
  | inr sa => exact mapOfSeed_increment hL hB heL heB _ _ (sign_cases _) sa.2.property sa.1.property

theorem codeMap_seed (sa : {s : Bool // B ∣ L} × {a : Crown B // a.val%2=0}) :
    values hL (codeMap hL hB heL heB (.inr sa)) 0=sa.2.val.val :=
  mapOfSeed_value hL hB heL heB _ _ (sign_cases _) sa.2.property sa.1.property ⟨sa.2.val.nonneg,sa.2.val.lt_len⟩

theorem code_injective :
    Function.Injective (fun c : Codes L B => (Quotient.mk (fenceSetoid _ _) (codeMap hL hB heL heB c) : Classes (Crown L) (Crown B))) := by
  intro c e hh
  have hf : Fence (codeMap hL hB heL heB c) (codeMap hL hB heL heB e) := Quotient.exact hh
  have hi := increment_fence hL hB heL hf
  rw [codeMap_increment,codeMap_increment] at hi
  cases c with
  | inl c =>
    cases e with
    | inl e =>
      simp only [codeIncrement] at hi
      exact congrArg Sum.inl (Subtype.ext (mul_left_cancel₀ (by omega : B≠0) hi))
    | inr e =>
      simp only [codeIncrement] at hi
      have h := c.property
      rcases sign_cases e.1.val with h'|h' <;> rw [h'] at hi <;> simp at hi <;> omega
  | inr c =>
    cases e with
    | inl e =>
      simp only [codeIncrement] at hi
      have h := e.property
      rcases sign_cases c.1.val with h'|h' <;> rw [h'] at hi <;> simp at hi <;> omega
    | inr e =>
      have ht : increment hL (codeMap hL hB heL heB (.inr c))=L ∨
          increment hL (codeMap hL hB heL heB (.inr c))= -L := by
        rw [codeMap_increment]; simp only [codeIncrement]
        rcases sign_cases c.1.val with h|h <;> simp [h]
      have heq := saturated_fence hL hB heL heB ht hf
      have hz := congrArg (fun f => values hL f 0) heq
      rw [codeMap_seed,codeMap_seed] at hz
      simp only [codeIncrement] at hi
      apply congrArg Sum.inr
      apply Prod.ext
      · exact Subtype.ext (sign_injective (mul_right_cancel₀ (by omega : L≠0) hi))
      · exact Subtype.ext (Crown.ext' hz)

theorem code_surjective :
    Function.Surjective (fun c : Codes L B => (Quotient.mk (fenceSetoid _ _) (codeMap hL hB heL heB c) : Classes (Crown L) (Crown B))) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ f =>
    have hd := increment_dvd hL hB heL f
    have hb := increment_bounds hL hB heL heB f
    by_cases hs : -L < increment hL f ∧ increment hL f < L
    · obtain ⟨k,hk⟩ := hd
      let c : Codes L B := .inl ⟨k,hk ▸ hs⟩
      refine ⟨c,Quotient.sound ?_⟩
      change Fence (codeMap hL hB heL heB c) f
      have hh := codeMap_increment hL hB heL heB c
      change increment hL (codeMap hL hB heL heB c)=B*k at hh
      rw [← hk] at hh
      exact strict_class hL hB heL heB hh (hh.symm ▸ hs)
    · have ht : increment hL f=L ∨ increment hL f= -L := by omega
      have hl : B ∣ L := by rcases ht with h|h <;> rw [h] at hd; exact hd; exact Int.dvd_neg.mp hd
      let s : Bool := decide (increment hL f=L)
      let a : {a : Crown B // a.val%2=0} :=
        ⟨f (res L hL 0),saturated_base_even hL hB heL heB ht⟩
      let c : Codes L B := .inr (⟨s,hl⟩,a)
      have hinc : sign s*L=increment hL f := by
        rcases ht with ht|ht
        · simp [s,sign,ht]
        · have hh : increment hL f≠L := by omega
          simp [s,sign,ht]; omega
      have hh := codeMap_increment hL hB heL heB c
      change increment hL (codeMap hL hB heL heB c)=sign s*L at hh
      rw [hinc] at hh
      have h0 := codeMap_seed hL hB heL heB (⟨s,hl⟩,a)
      refine ⟨c,Quotient.sound ?_⟩
      change Fence (codeMap hL hB heL heB c) f
      have heq := saturated_unique hL hB heL heB ht hh.symm h0.symm
      rw [heq]
      exact Fence.refl _

noncomputable def classCodes : Codes L B ≃ Classes (Crown L) (Crown B) :=
  Equiv.ofBijective _ ⟨code_injective hL hB heL heB,code_surjective hL hB heL heB⟩

end FiniteCircle
