module

public import Gamma796.Fast
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace Erdos796.FiniteCertificate

/-- Completeness of the existing two-bit-set collision checker. The second
set is always a subset of the first. -/
theorem scan_complete_aux (ps : List (ℕ × ℕ)) (a b : ℕ)
    (hinv : ∀ m, b.testBit m = true → a.testBit m = true)
    (h : ∀ m, (ps.filter (fun p => decide (p.1*p.2=m))).length +
        (a.testBit m).toNat + (b.testBit m).toNat ≤ 2) :
    scan a b ps = true := by
  induction ps generalizing a b with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    have hb : b.testBit (x*y) = false := by
      cases eq : b.testBit (x*y)
      · rfl
      · have hh := h (x*y)
        have ha := hinv _ eq
        simp [eq, ha] at hh
    cases ha : a.testBit (x*y)
    · simp only [scan,hb,ha,Bool.false_eq_true,ite_false]
      apply ih
      · intro m hm
        have hh := hinv m hm
        simp [Nat.testBit_or,hh]
      · intro m
        have hh := h m
        by_cases e : x*y=m
        · subst m
          simp [Nat.testBit_or,ha,hb] at hh ⊢
          omega
        · simpa [List.filter_cons,Nat.testBit_or,Nat.testBit_two_pow,e] using hh
    · simp only [scan,hb,ha,Bool.false_eq_true,ite_false,ite_true]
      apply ih
      · intro m hm
        by_cases e : x*y=m
        · simpa [← e] using ha
        · apply hinv m
          simpa [Nat.testBit_or,Nat.testBit_two_pow,e] using hm
      · intro m
        have hh := h m
        by_cases e : x*y=m
        · subst m
          simp [Nat.testBit_or,ha,hb] at hh ⊢
          omega
        · simpa [List.filter_cons,Nat.testBit_or,Nat.testBit_two_pow,e] using hh

theorem scan_complete (A B : List ℕ) (hA : A.Nodup) (hB : B.Nodup)
    (h : ∀ m, productRepCount A.toFinset B.toFinset m ≤ 2) :
    scan 0 0 (A ×ˢ B) = true := by
  apply scan_complete_aux
  · simp
  · intro m
    have hn := (hA.product hB).filter (fun p => decide (p.1*p.2=m))
    have hprod : (A ×ˢ B).toFinset = A.toFinset ×ˢ B.toFinset := by
      ext p
      obtain ⟨x,y⟩ := p
      simp [List.mem_product]
    have hh := h m
    rw [productRepCount,← hprod,List.filter_toFinset,List.toFinset_card_of_nodup hn] at hh
    simpa using hh

def fastPair (A B : Finset ℕ) : Bool :=
  scan 0 0 ((A.sort (· ≤ ·)) ×ˢ (B.sort (· ≤ ·)))

theorem fastPair_iff (A B : Finset ℕ) :
    fastPair A B = true ↔ Certificate.PairCompatible A B := by
  rw [Certificate.pairCompatible_iff_all_products]
  constructor
  · intro h m
    exact scan_sound (by simp) (by simp) h m
  · intro h
    apply scan_complete _ _ (Finset.sort_nodup _ _) (Finset.sort_nodup _ _)
    change ∀ m, productRepCount A B m ≤ 2 at h
    simpa using h

theorem pairCompatible_symm {A B : Finset ℕ} (h : Certificate.PairCompatible A B) :
    Certificate.PairCompatible B A := by
  apply (Certificate.pairCompatible_iff_all_products _ _).mpr
  intro m
  change productRepCount B A m ≤ 2
  rw [← productRepCount_swap A B m]
  exact (Certificate.pairCompatible_iff_all_products _ _).mp h m

end Erdos796.FiniteCertificate
