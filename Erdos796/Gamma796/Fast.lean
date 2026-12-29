module

public import Gamma796.Checker

@[expose] public section

/-! Two bit sets record which products have occurred once or twice.
The proof counts the ordered Cartesian product including the diagonal. -/

namespace Erdos796.FiniteCertificate

abbrev Block := ℕ × List ℕ

def scan (a b : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (x,y) :: ps =>
    let m := x * y
    if b.testBit m then false
    else if a.testBit m then scan a (b ||| (2 ^ m)) ps
    else scan (a ||| (2 ^ m)) b ps

private theorem scan_le (ps : List (ℕ × ℕ)) (m a b : ℕ)
    (h : scan a b ps = true) :
    (ps.filter (fun p => decide (p.1 * p.2 = m))).length +
      (a.testBit m).toNat + (b.testBit m).toNat ≤ 2 := by
  induction ps generalizing a b with
  | nil =>
    simp only [List.filter_nil, List.length_nil]
    cases a.testBit m <;> cases b.testBit m <;> decide
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    simp only [scan] at h
    split at h
    · contradiction
    · rename_i hb
      split at h
      · rename_i ha
        have t := ih _ _ h
        by_cases e : x * y = m
        · subst m
          simp [Nat.testBit_or, ha, hb] at t ⊢
          omega
        · simpa [List.filter_cons, Nat.testBit_or, Nat.testBit_two_pow, e] using t
      · rename_i ha
        have t := ih _ _ h
        by_cases e : x * y = m
        · subst m
          simp [Nat.testBit_or, ha, hb] at t ⊢
          omega
        · simpa [List.filter_cons, Nat.testBit_or, Nat.testBit_two_pow, e] using t

theorem scan_sound {A B : List ℕ} {S T : Finset ℕ}
    (hA : S ⊆ A.toFinset) (hB : T ⊆ B.toFinset)
    (h : scan 0 0 (A ×ˢ B) = true) (m : ℕ) :
    productRepCount S T m ≤ 2 := by
  let xs := (A ×ˢ B).filter (fun p => decide (p.1 * p.2 = m))
  have hsub : ((S ×ˢ T).filter fun uv => uv.1 * uv.2 = m) ⊆ xs.toFinset := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hm
    apply List.mem_toFinset.mpr
    exact List.mem_filter.mpr ⟨List.mem_product.mpr
      ⟨List.mem_toFinset.mp (hA hx), List.mem_toFinset.mp (hB hy)⟩, decide_eq_true he⟩
  refine (Finset.card_le_card hsub).trans ((List.toFinset_card_le xs).trans ?_)
  simpa [xs] using scan_le (A ×ˢ B) m 0 0 h

/-- Use the first parent whose cutoff is at least j, restricted to [1,j].
A missing block gives the empty set. -/
def fiber (bs : List Block) (j : ℕ) : Finset ℕ :=
  match bs.find? (fun b => decide (j ≤ b.1)) with
  | some b => b.2.toFinset ∩ positiveIcc j
  | none => ∅

def checkBlocks (bs : List Block) : Bool :=
  bs.all fun b => bs.all fun c => scan 0 0 (b.2 ×ˢ c.2)

theorem blocks_compatible {bs : List Block} (h : checkBlocks bs = true)
    (J : ℕ) : CompatiblePrefix J (fiber bs) := by
  constructor
  · intro j _
    unfold fiber
    split
    · exact Finset.inter_subset_right
    · exact Finset.empty_subset _
  · intro i _ j _ m
    simp only [checkBlocks, List.all_eq_true] at h
    unfold fiber
    split
    · rename_i b hb
      split
      · rename_i c hc
        exact scan_sound Finset.inter_subset_left Finset.inter_subset_left
          (h b (List.mem_of_find?_eq_some hb) c (List.mem_of_find?_eq_some hc)) m
      · simp [productRepCount]
    · simp [productRepCount]

theorem blocks_le_Gamma {bs : List Block} {J : ℕ} {q : ℚ}
    (h : checkBlocks bs = true) (hs : score J (fiber bs) = q) : (q : ℝ) ≤ Gamma := by
  rw [← hs, cast_score]
  exact prefixScore_le_Gamma (blocks_compatible h J)

end Erdos796.FiniteCertificate
