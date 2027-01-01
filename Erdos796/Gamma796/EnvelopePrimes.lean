module

public import Gamma796.EnvelopeSearch

@[expose] public section

/-! At a fixed cutoff, every prime larger than half the cutoff is isolated:
it divides only itself. Force every such prime in every parent. This shrinks
the vertex enumeration without changing the exact optimization problem. -/

namespace Erdos796.Envelope

def IsIsolated (J p : ℕ) : Prop := p.Prime ∧ p ≤ J ∧ J < 2*p

def isolatedPrimes (J : ℕ) : Finset ℕ :=
  (positiveIcc J).filter (fun p => p.Prime ∧ J < 2*p)

theorem isolatedPrimes_spec {J p : ℕ} (h : p ∈ isolatedPrimes J) : IsIsolated J p := by
  obtain ⟨hp,hq,hbig⟩ := Finset.mem_filter.mp h
  exact ⟨hq,(mem_positiveIcc.mp hp).2,hbig⟩

theorem isolated_subset {J : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, IsIsolated J p) :
    P ⊆ positiveIcc J := by
  intro p hp
  exact mem_positiveIcc.mpr ⟨(hP p hp).1.pos,(hP p hp).2.1⟩

theorem union_isolated_compatible {J : ℕ} {A B P : Finset ℕ}
    (hP : ∀ p ∈ P, IsIsolated J p)
    (hA : A ⊆ positiveIcc J) (hB : B ⊆ positiveIcc J)
    (h : ∀ m, productRepCount A B m ≤ 2) :
    ∀ m, productRepCount (A ∪ P) (B ∪ P) m ≤ 2 := by
  induction P using Finset.induction_on with
  | empty => simpa using h
  | @insert p P hp ih =>
    have hp' := hP p (Finset.mem_insert_self _ _)
    have hP' : ∀ q ∈ P, IsIsolated J q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    rw [Finset.union_insert, Finset.union_insert]
    exact isolated_insert hp'.1 hp'.2.1 hp'.2.2
      (Finset.union_subset hA (isolated_subset hP'))
      (Finset.union_subset hB (isolated_subset hP')) (ih hP')

def forcePool (K : Pool) (P : Finset ℕ) : Pool := K.image (fun A => A ∪ P)

theorem forcePool_valid {J : ℕ} {K : Pool} {P : Finset ℕ}
    (hK : ValidPool J K) (hP : ∀ p ∈ P, IsIsolated J p) :
    ValidPool J (forcePool K P) := by
  constructor
  · intro A hA
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hA
    exact Finset.union_subset (hK.1 U hU) (isolated_subset hP)
  · intro A hA B hB
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hB
    exact (Certificate.pairCompatible_iff_all_products _ _).mpr
      (union_isolated_compatible hP (hK.1 U hU) (hK.1 V hV)
        ((Certificate.pairCompatible_iff_all_products _ _).mp (hK.2 U hU V hV)))

theorem profile_le_force (K : Pool) (P : Finset ℕ) (j : ℕ) :
    profile K j ≤ profile (forcePool K P) j := by
  rw [← envelope_card]
  have hm := parent_mem K j
  rcases Finset.mem_insert.mp hm with h | h
  · simp [envelope, trace, h]
  · have hmem : parent K j ∪ P ∈ forcePool K P :=
      Finset.mem_image.mpr ⟨parent K j,h,rfl⟩
    refine (Finset.card_le_card (Finset.inter_subset_inter (Finset.subset_union_left) (by rfl))).trans
      (le_profile hmem j)

theorem score_le_force (J : ℕ) (K : Pool) (P : Finset ℕ) :
    poolScore J K ≤ poolScore J (forcePool K P) := by
  rw [poolScore_eq,poolScore_eq]
  have h := prefix_mono (J := J) (U := envelope K) (V := envelope (forcePool K P))
      (fun j _ => by simp only [envelope_card]; exact profile_le_force K P j)
  rw [← FiniteCertificate.cast_score, ← FiniteCertificate.cast_score] at h
  exact_mod_cast h

def forcedVertices (J : ℕ) (P : Finset ℕ) : Pool :=
  (vertices J).filter (fun A => P ⊆ A)

/-- Generate the reduced vertex set directly, rather than first enumerating
all subsets and discarding those without the forced primes. -/
def forcedList (J : ℕ) (P : Finset ℕ) : List (Finset ℕ) :=
  ((((positiveIcc J \ P).sort (· ≤ ·)).sublists.map
      (fun l => l.toFinset ∪ P))).filter
    (fun A => FiniteCertificate.fastPair A A)

theorem mem_forcedList {J : ℕ} {P : Finset ℕ} (hP : P ⊆ positiveIcc J) (A : Finset ℕ) :
    A ∈ forcedList J P ↔ A ∈ forcedVertices J P := by
  simp only [forcedList, List.mem_filter, FiniteCertificate.fastPair_iff, List.mem_map,
    List.mem_sublists, forcedVertices, vertices, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨l,hl,rfl⟩,ha⟩
    exact ⟨⟨Finset.union_subset (fun x hx =>
      (Finset.mem_sdiff.mp ((Finset.mem_sort _).mp
        (hl.subset (List.mem_toFinset.mp hx)))).1) hP,ha⟩,Finset.subset_union_right⟩
  · rintro ⟨⟨ha,hc⟩,hPA⟩
    let l := ((positiveIcc J \ P).sort (· ≤ ·)).filter (fun x => decide (x ∈ A))
    refine ⟨⟨l,List.filter_sublist,?_⟩,hc⟩
    ext x
    simp only [l,Finset.mem_union,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,
      Finset.mem_sort,Finset.mem_sdiff]
    constructor
    · rintro (h | h)
      · exact h.2
      · exact hPA h
    · intro hx
      by_cases hp : x ∈ P
      · exact Or.inr hp
      · exact Or.inl ⟨⟨ha hx,hp⟩,hx⟩

def orderedForced (J : ℕ) (P : Finset ℕ) : List (Finset ℕ) :=
  (((forcedList J P).map fun A => (poolScore J {A}, A)).mergeSort
    (fun a b => decide (b.1 ≤ a.1))).map Prod.snd

theorem mem_orderedForced {J : ℕ} {P : Finset ℕ} (hP : P ⊆ positiveIcc J) (A : Finset ℕ) :
    A ∈ orderedForced J P ↔ A ∈ forcedVertices J P := by
  simpa [orderedForced] using mem_forcedList hP A

theorem forced_root_state {J : ℕ} {P : Finset ℕ} (hP : P ⊆ positiveIcc J) :
    State J ∅ (orderedForced J P) := by
  refine ⟨valid_empty J, fun a ha => ?_⟩
  have hm := Finset.mem_filter.mp (Finset.mem_filter.mp
    ((mem_orderedForced hP a).mp ha)).1
  simpa [ValidPool] using And.intro (Finset.mem_powerset.mp hm.1) hm.2

theorem force_subset_vertices {J : ℕ} {P : Finset ℕ} {K : Pool}
    (h : ValidPool J (forcePool K P)) : forcePool K P ⊆ forcedVertices J P := by
  intro a ha
  refine Finset.mem_filter.mpr ⟨valid_subset_vertices h ha,?_⟩
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
  exact Finset.subset_union_right

/-- Exact optimized cutoff value with both clique pruning and isolated-prime
reduction. It is executable for every finite input. -/
def fastOptimum (J : ℕ) : ℚ :=
  let R := orderedForced J (isolatedPrimes J)
  search J R.length ∅ R (poolScore J ∅)

theorem fastOptimum_eq_pool (J : ℕ) : fastOptimum J = poolOptimum J := by
  have hp : ∀ p ∈ isolatedPrimes J, IsIsolated J p := fun _ => isolatedPrimes_spec
  have hP := isolated_subset hp
  apply le_antisymm
  · exact search_le J _ (forced_root_state hP) (score_le_optimum (valid_empty J))
  · obtain ⟨K,hK,hEq⟩ := Finset.exists_mem_eq_sup' (pools_nonempty J) (poolScore J)
    have hv := (Finset.mem_filter.mp hK).2
    rw [poolOptimum,hEq]
    refine (score_le_force J K (isolatedPrimes J)).trans ?_
    have hF := forcePool_valid hv hp
    apply search_complete J _ _ le_rfl hF (Finset.empty_subset _)
    intro a ha
    simp only [Finset.empty_union,List.mem_toFinset]
    exact (mem_orderedForced hP a).mpr (force_subset_vertices hF ha)

theorem fastOptimum_eq (J : ℕ) : fastOptimum J = Enumeration.optimum J := by
  rw [fastOptimum_eq_pool, poolOptimum_eq]

def approx (t : ℕ) : ℚ := fastOptimum ((12*t)^6+1)

theorem approx_eq (t : ℕ) : approx t = Enumeration.approx t := by
  simp [approx, Enumeration.approx, fastOptimum_eq]

theorem approx_spec {t : ℕ} (ht : 0 < t) :
    0 < Gamma - (approx t : ℝ) ∧ Gamma - (approx t : ℝ) < 1 / (t : ℝ) := by
  rw [approx_eq]
  exact Enumeration.approx_spec ht

end Erdos796.Envelope
