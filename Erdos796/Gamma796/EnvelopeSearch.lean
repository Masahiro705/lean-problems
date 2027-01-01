module

public import Gamma796.Envelope
public import Gamma796.EnvelopeFastPair
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sublists

@[expose] public section

/-! A terminating branch-and-bound solver for the finite parent-pool problem.
The incumbent is never decreased; bounds use the envelope of *all* remaining
vertices, not just mutually compatible ones. -/

namespace Erdos796.Envelope

theorem valid_subset {J : ℕ} {K L : Pool} (h : ValidPool J L) (hsub : K ⊆ L) :
    ValidPool J K :=
  ⟨fun A hA => h.1 A (hsub hA), fun A hA B hB => h.2 A (hsub hA) B (hsub hB)⟩

theorem valid_mem_pools {J : ℕ} {K : Pool} (h : ValidPool J K) : K ∈ pools J :=
  Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (fun A hA => Finset.mem_powerset.mpr (h.1 A hA)), h⟩

theorem score_le_optimum {J : ℕ} {K : Pool} (h : ValidPool J K) :
    poolScore J K ≤ poolOptimum J :=
  Finset.le_sup' (poolScore J) (valid_mem_pools h)

theorem valid_empty (J : ℕ) : ValidPool J ∅ := by simp [ValidPool]

def Edge (a b : Finset ℕ) : Prop :=
  Certificate.PairCompatible a b ∧ Certificate.PairCompatible b a

instance (a b : Finset ℕ) : Decidable (Edge a b) := by unfold Edge; infer_instance

def neighbors (a : Finset ℕ) (R : List (Finset ℕ)) : List (Finset ℕ) :=
  R.filter (fun b => FiniteCertificate.fastPair a b)

theorem mem_neighbors {a b : Finset ℕ} {R : List (Finset ℕ)} :
    b ∈ neighbors a R ↔ b ∈ R ∧ Edge a b := by
  simp only [neighbors,List.mem_filter,FiniteCertificate.fastPair_iff,Edge]
  exact ⟨fun h => ⟨h.1,h.2,FiniteCertificate.pairCompatible_symm h.2⟩,fun h => ⟨h.1,h.2.1⟩⟩

theorem valid_double_insert {J : ℕ} {K : Pool} {a b : Finset ℕ}
    (ha : ValidPool J (insert a K)) (hb : ValidPool J (insert b K)) (he : Edge a b) :
    ValidPool J (insert b (insert a K)) := by
  constructor
  · intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · subst x
      exact hb.1 _ (Finset.mem_insert_self _ _)
    · exact ha.1 x hx
  · intro x hx y hy
    rcases Finset.mem_insert.mp hx with hx | hx
    · subst x
      rcases Finset.mem_insert.mp hy with hy | hy
      · subst y
        exact hb.2 _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_self _ _)
      · rcases Finset.mem_insert.mp hy with hy | hy
        · subst y
          exact he.2
        · exact hb.2 _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem hy)
    · rcases Finset.mem_insert.mp hy with hy | hy
      · subst y
        rcases Finset.mem_insert.mp hx with hx | hx
        · subst x
          exact he.1
        · exact hb.2 _ (Finset.mem_insert_of_mem hx) _ (Finset.mem_insert_self _ _)
      · exact ha.2 _ hx _ hy

def State (J : ℕ) (K : Pool) (R : List (Finset ℕ)) : Prop :=
  ValidPool J K ∧ ∀ a ∈ R, ValidPool J (insert a K)

theorem state_skip {J : ℕ} {K : Pool} {a : Finset ℕ} {R : List (Finset ℕ)}
    (h : State J K (a::R)) : State J K R :=
  ⟨h.1, fun b hb => h.2 b (List.mem_cons_of_mem _ hb)⟩

theorem state_take {J : ℕ} {K : Pool} {a : Finset ℕ} {R : List (Finset ℕ)}
    (h : State J K (a::R)) : State J (insert a K) (neighbors a R) := by
  have ha := h.2 a (List.mem_cons_self ..)
  refine ⟨ha, fun b hb => ?_⟩
  obtain ⟨hmem,he⟩ := mem_neighbors.mp hb
  exact valid_double_insert ha (h.2 b (List.mem_cons_of_mem _ hmem)) he

theorem profile_empty (j : ℕ) : profile ∅ j = 0 := by
  simp [profile, choices, trace]

theorem profile_union (K L : Pool) (j : ℕ) :
    profile (K ∪ L) j = max (profile K j) (profile L j) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro A ha
    rcases Finset.mem_insert.mp ha with h | h
    · subst A
      simp [trace]
    · rcases Finset.mem_union.mp h with h | h
      · exact (le_profile h j).trans (le_max_left _ _)
      · exact (le_profile h j).trans (le_max_right _ _)
  · exact max_le (profile_mono Finset.subset_union_left j)
      (profile_mono Finset.subset_union_right j)

theorem profile_singleton (A : Finset ℕ) (j : ℕ) :
    profile {A} j = (trace A j).card := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro B hb
    rcases Finset.mem_insert.mp hb with h | h
    · subst B
      simp [trace]
    · simpa using Finset.mem_singleton.mp h ▸ le_rfl
  · exact le_profile (Finset.mem_singleton_self _) j

def listProfile (j : ℕ) : List (Finset ℕ) → ℕ
  | [] => 0
  | a::R => max (trace a j).card (listProfile j R)

theorem listProfile_eq (j : ℕ) (R : List (Finset ℕ)) :
    listProfile j R = profile R.toFinset j := by
  induction R with
  | nil => simp [listProfile,profile_empty]
  | cons a R ih =>
    rw [listProfile,ih,List.toFinset_cons,← Finset.singleton_union,profile_union,profile_singleton]

/-- Compute the same upper envelope without constructing/deduplicating the
union of the available vertices as a Finset. -/
def boundExcess (K : Pool) (R : List (Finset ℕ)) (j : ℕ) : ℤ :=
  (max (profile K j) (listProfile j R) : ℤ) - 1 - Nat.primeCounting j

def boundScore (J : ℕ) (K : Pool) (R : List (Finset ℕ)) : ℚ :=
  (∑ k ∈ Finset.range J, Certificate.cofactorWeight (k+1) * (boundExcess K R (k+1) : ℚ)) +
    (boundExcess K R J : ℚ) / ((J : ℚ) + 1)

theorem boundScore_eq (J : ℕ) (K : Pool) (R : List (Finset ℕ)) :
    boundScore J K R = poolScore J (K ∪ R.toFinset) := by
  simp [boundScore, boundExcess, poolScore, rationalExcess, profile_union, listProfile_eq]

/-- Fuel is a bound on the remaining list length: each recursive branch
strictly shortens that list. -/
def search (J : ℕ) : ℕ → Pool → List (Finset ℕ) → ℚ → ℚ
  | 0, K, _, best => max best (poolScore J K)
  | _+1, K, [], best => max best (poolScore J K)
  | fuel+1, K, a::R, best =>
    let best' := max best (poolScore J K)
    if boundScore J K (a::R) ≤ best' then best'
    else
      let yes := search J fuel (insert a K) (neighbors a R) best'
      search J fuel K R yes

theorem search_ge (J fuel : ℕ) (K : Pool) (R : List (Finset ℕ)) (best : ℚ) :
    best ≤ search J fuel K R best := by
  induction fuel generalizing K R best with
  | zero => exact le_max_left _ _
  | succ fuel ih =>
    cases R with
    | nil => exact le_max_left _ _
    | cons a R =>
      simp only [search]
      split
      · exact le_max_left _ _
      · exact (le_max_left best _).trans
          ((ih (insert a K) (neighbors a R) _).trans (ih K R _))

theorem search_le (J fuel : ℕ) {K : Pool} {R : List (Finset ℕ)} {best : ℚ}
    (hs : State J K R) (hb : best ≤ poolOptimum J) :
    search J fuel K R best ≤ poolOptimum J := by
  induction fuel generalizing K R best with
  | zero => exact max_le hb (score_le_optimum hs.1)
  | succ fuel ih =>
    cases R with
    | nil => exact max_le hb (score_le_optimum hs.1)
    | cons a R =>
      simp only [search]
      split
      · exact max_le hb (score_le_optimum hs.1)
      · exact ih (state_skip hs) (ih (state_take hs) (max_le hb (score_le_optimum hs.1)))

theorem insert_subset_of {a : Finset ℕ} {K C : Pool} (ha : a ∈ C) (hK : K ⊆ C) :
    insert a K ⊆ C := Finset.insert_subset ha hK

theorem take_completion {J : ℕ} {K C : Pool} {a : Finset ℕ} {R : List (Finset ℕ)}
    (hc : ValidPool J C) (hCa : a ∈ C) (hsub : C ⊆ K ∪ (a::R).toFinset) :
    C ⊆ insert a K ∪ (neighbors a R).toFinset := by
  intro b hb
  have hm := Finset.mem_union.mp (hsub hb)
  rcases hm with hK | hR
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_of_mem hK))
  · rw [List.toFinset_cons] at hR
    rcases Finset.mem_insert.mp hR with rfl | hR
    · simp
    · exact Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr
        (mem_neighbors.mpr ⟨List.mem_toFinset.mp hR,hc.2 a hCa b hb,hc.2 b hb a hCa⟩)))

theorem skip_completion {K C : Pool} {a : Finset ℕ} {R : List (Finset ℕ)}
    (hCa : a ∉ C) (hsub : C ⊆ K ∪ (a::R).toFinset) :
    C ⊆ K ∪ R.toFinset := by
  intro b hb
  rcases Finset.mem_union.mp (hsub hb) with hK | hR
  · exact Finset.mem_union.mpr (Or.inl hK)
  · rw [List.toFinset_cons] at hR
    rcases Finset.mem_insert.mp hR with rfl | hR
    · exact (hCa hb).elim
    · exact Finset.mem_union.mpr (Or.inr hR)

/-- Every valid continuation is bounded by the returned value. Thus even
a pruned branch cannot improve the final answer. -/
theorem search_complete (J fuel : ℕ) {K C : Pool} {R : List (Finset ℕ)} (best : ℚ)
    (hlen : R.length ≤ fuel) (hc : ValidPool J C) (hK : K ⊆ C)
    (hsub : C ⊆ K ∪ R.toFinset) :
    poolScore J C ≤ search J fuel K R best := by
  induction fuel generalizing K R best with
  | zero =>
    have hr : R = [] := List.length_eq_zero_iff.mp (by omega)
    subst R
    exact (poolScore_mono J (by simpa using hsub)).trans (le_max_right _ _)
  | succ fuel ih =>
    cases R with
    | nil => exact (poolScore_mono J (by simpa using hsub)).trans (le_max_right _ _)
    | cons a R =>
      have hl : R.length ≤ fuel := by simp at hlen; omega
      simp only [search]
      split
      · rename_i hp
        rw [boundScore_eq] at hp
        exact (completion_bound J hsub).trans hp
      · by_cases ha : a ∈ C
        · have hl' : (neighbors a R).length ≤ fuel :=
            (List.length_filter_le _ _).trans hl
          exact (ih _ hl' (insert_subset_of ha hK) (take_completion hc ha hsub)).trans
            (search_ge J fuel K R _)
        · exact ih _ hl hK (skip_completion ha hsub)

def vertices (J : ℕ) : Pool :=
  (positiveIcc J).powerset.filter (fun a => Certificate.PairCompatible a a)

def vertexList (J : ℕ) : List (Finset ℕ) :=
  (((positiveIcc J).sort (· ≤ ·)).sublists.map List.toFinset).filter
    (fun A => FiniteCertificate.fastPair A A)

theorem mem_vertexList (J : ℕ) (A : Finset ℕ) :
    A ∈ vertexList J ↔ A ∈ vertices J := by
  simp only [vertexList, List.mem_filter, FiniteCertificate.fastPair_iff, List.mem_map,
    List.mem_sublists, vertices, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨l,hl,rfl⟩,ha⟩
    exact ⟨fun x hx => (Finset.mem_sort _).mp (hl.subset (List.mem_toFinset.mp hx)),ha⟩
  · rintro ⟨ha,hc⟩
    let l := ((positiveIcc J).sort (· ≤ ·)).filter (fun x => decide (x ∈ A))
    refine ⟨⟨l,List.filter_sublist,?_⟩,hc⟩
    ext x
    simp only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,Finset.mem_sort]
    exact ⟨fun h => h.2,fun h => ⟨ha h,h⟩⟩

/-- Sort once by standalone score, purely a search heuristic; it changes no set. -/
def orderedVertices (J : ℕ) : List (Finset ℕ) :=
  (((vertexList J).map fun A => (poolScore J {A}, A)).mergeSort
    (fun a b => decide (b.1 ≤ a.1))).map Prod.snd

theorem mem_orderedVertices (J : ℕ) (A : Finset ℕ) :
    A ∈ orderedVertices J ↔ A ∈ vertices J := by
  simpa [orderedVertices] using mem_vertexList J A

theorem root_state (J : ℕ) : State J ∅ (orderedVertices J) := by
  refine ⟨valid_empty J, fun a ha => ?_⟩
  have hm := Finset.mem_filter.mp ((mem_orderedVertices J _).mp ha)
  simpa [ValidPool] using And.intro (Finset.mem_powerset.mp hm.1) hm.2

theorem valid_subset_vertices {J : ℕ} {K : Pool} (h : ValidPool J K) :
    K ⊆ vertices J := fun a ha => Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (h.1 a ha), h.2 a ha a ha⟩

/-- Exact executable optimizer with branch-and-bound; the old enumerator
remains an independent specification. -/
def unstrippedOptimum (J : ℕ) : ℚ :=
  let R := orderedVertices J
  search J R.length ∅ R (poolScore J ∅)

theorem unstrippedOptimum_eq_pool (J : ℕ) : unstrippedOptimum J = poolOptimum J := by
  apply le_antisymm
  · exact search_le J _ (root_state J) (score_le_optimum (valid_empty J))
  · obtain ⟨K,hK,hEq⟩ := Finset.exists_mem_eq_sup' (pools_nonempty J) (poolScore J)
    have hv := (Finset.mem_filter.mp hK).2
    rw [poolOptimum,hEq]
    apply search_complete J _ _ le_rfl hv (Finset.empty_subset _)
    intro a ha
    simp only [Finset.empty_union, List.mem_toFinset]
    exact (mem_orderedVertices J _).mpr (valid_subset_vertices hv ha)

theorem unstrippedOptimum_eq (J : ℕ) : unstrippedOptimum J = Enumeration.optimum J := by
  rw [unstrippedOptimum_eq_pool, poolOptimum_eq]

end Erdos796.Envelope
