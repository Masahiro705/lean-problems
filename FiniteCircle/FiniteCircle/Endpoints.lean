import FiniteCircle.Classification

namespace FiniteCircle

variable {L B P : ℤ} (hL : 0<L) (hB : 4≤B) (heL : L%2=0) (heB : B%2=0)

theorem saturated_pos {x : ℤ → ℤ} (hL : 0<L) (hx : Walk x) (hp : Period L L x) :
    ∀ i, x (i+1)=x i+1 := by
  intro i
  have h := edge_bounds (hx i)
  have hh := walk_bounds hx (i+1) (L-1).toNat
  rw [Int.toNat_of_nonneg (by omega : 0≤L-1),show i+1+(L-1)=i+L by ring,hp i] at hh
  omega

theorem saturated_neg {x : ℤ → ℤ} (hL : 0<L) (hx : Walk x) (hp : Period L (-L) x) :
    ∀ i, x (i+1)=x i-1 := by
  intro i
  have h := edge_bounds (hx i)
  have hh := walk_bounds hx (i+1) (L-1).toNat
  rw [Int.toNat_of_nonneg (by omega : 0≤L-1),show i+1+(L-1)=i+L by ring,hp i] at hh
  omega

include hB heL heB in
theorem increment_bounds (f : Crown L →o Crown B) :
    -L ≤ increment hL f ∧ increment hL f≤L :=
  increment_bound hL.le (lift_walk hL hB heL heB f) (lift_period hL f)

include hB heL heB in
theorem saturated_formula {f : Crown L →o Crown B}
    (ht : increment hL f=L ∨ increment hL f= -L) :
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧ increment hL f=s*L ∧
      ∀ i, lift hL f i=values hL f 0+s*i := by
  have hx := lift_walk hL hB heL heB f
  have hp := lift_period hL f
  rcases ht with h|h
  · rw [h] at hp
    have hs := saturated_pos hL hx hp
    refine ⟨1,Or.inl rfl,by simp [h],?_⟩
    have hh : lift hL f = fun i => values hL f 0+1*i := by
      apply same_increments
      · intro i; rw [hs i]; simp <;> ring
      · simp [lift]
    exact fun i => congrFun hh i
  · rw [h] at hp
    have hs := saturated_neg hL hx hp
    refine ⟨-1,Or.inr rfl,by simp [h],?_⟩
    have hh : lift hL f = fun i => values hL f 0+(-1)*i := by
      apply same_increments
      · intro i; rw [hs i]; simp <;> ring
      · simp [lift]
    exact fun i => congrFun hh i

include hB heL heB in
theorem saturated_base_even {f : Crown L →o Crown B}
    (ht : increment hL f=L ∨ increment hL f= -L) :
    values hL f 0%2=0 := by
  obtain ⟨s,hs,_,hf⟩ := saturated_formula hL hB heL heB ht
  have h := lift_walk hL hB heL heB f 0
  rw [hf 0,hf (0+1)] at h
  unfold Edge at h
  rcases hs with rfl|rfl <;> omega

include hB heL heB in
theorem saturated_unique {f g : Crown L →o Crown B}
    (ht : increment hL f=L ∨ increment hL f= -L) (h : increment hL f=increment hL g)
    (h0 : values hL f 0=values hL g 0) : f=g := by
  obtain ⟨s,hs,hf,hform⟩ := saturated_formula hL hB heL heB ht
  obtain ⟨t,ht',hg,hform'⟩ := saturated_formula hL hB heL heB (h ▸ ht)
  have hst : s=t := by
    rcases hs with rfl|rfl <;> rcases ht' with rfl|rfl <;> simp at hf hg ⊢ <;> omega
  ext a
  have hfa := lift_res hL hB heL f a.val
  have hga := lift_res hL hB heL g a.val
  rw [hform,hst,h0] at hfa
  rw [hform'] at hga
  rw [hfa] at hga
  simp only [values,res_self] at hga
  exact hga

include hB heL heB in
theorem saturated_injective_neighbors {f : Crown L →o Crown B}
    (ht : increment hL f=L ∨ increment hL f= -L) (i : ℤ) :
    f (res L hL (i-1)) ≠ f (res L hL (i+1)) := by
  obtain ⟨s,hs,_,hf⟩ := saturated_formula hL hB heL heB ht
  intro h
  have hl := lift_res hL hB heL f (i-1)
  have hr := lift_res hL hB heL f (i+1)
  rw [hf] at hl hr
  have h' : values hL f (i-1)=values hL f (i+1) := congrArg Crown.val h
  have hh := hl.trans (h'.trans hr.symm)
  have heq := mod_inj_small (by omega : 0<B) hh
  rcases hs with rfl|rfl <;> simp at heq <;> omega

include hB heL heB in
theorem saturated_parity {f : Crown L →o Crown B}
    (ht : increment hL f=L ∨ increment hL f= -L) (i : ℤ) :
    (f (res L hL i)).val%2=i%2 := by
  obtain ⟨s,hs,_,hf⟩ := saturated_formula hL hB heL heB ht
  have hl := lift_res hL hB heL f i
  rw [hf] at hl
  have h := parity_mod heB (values hL f 0+s*i)
  rw [hl] at h
  have hzero := saturated_base_even hL hB heL heB ht
  change values hL f i%2=i%2
  rcases hs with rfl|rfl <;> simp at h <;> omega

include hB heL heB in
theorem saturated_le {f g : Crown L →o Crown B}
    (ht : increment hL f=L ∨ increment hL f= -L) (h : f≤g) : f=g := by
  have hfixed (i : ℤ) (hi : i%2=1) : f (res L hL i)=g (res L hL i) := by
    rcases h (res L hL i) with hh|⟨ha,_,_⟩
    · exact hh
    · have := saturated_parity hL hB heL heB ht i; omega
  ext a
  let i := a.val
  have he : res L hL i=a := res_self a
  by_cases hi : i%2=1
  · exact congrArg Crown.val (by simpa [he] using hfixed i hi)
  have hpar : i%2=0 := by omega
  have hj₁ := hfixed (i-1) (by omega)
  have hj₂ := hfixed (i+1) (by omega)
  have h₁ := g.monotone (res_adjacent_ge (h:=hL) heL (i:=i-1) (by omega))
  rw [sub_add_cancel,← hj₁] at h₁
  have h₂ := g.monotone (res_adjacent_le (h:=hL) heL hpar)
  rw [← hj₂] at h₂
  have hh := h (res L hL i)
  rcases hh with hh|⟨_,hc,_⟩
  · rw [he] at hh
    exact congrArg Crown.val hh
  have h₁' : g (res L hL i)=f (res L hL (i-1)) := by
    rcases h₁ with hh|⟨hh,_,_⟩
    · exact hh
    · omega
  have h₂' : g (res L hL i)=f (res L hL (i+1)) := by
    rcases h₂ with hh|⟨hh,_,_⟩
    · exact hh
    · omega
  exact False.elim (saturated_injective_neighbors hL hB heL heB ht i (h₁'.symm.trans h₂'))

include hB heL heB in
theorem saturated_fence {f g : Crown L →o Crown B}
    (ht : increment hL f=L ∨ increment hL f= -L) (h : Fence f g) : f=g := by
  induction h with
  | rel _ _ h => exact saturated_le hL hB heL heB ht h
  | refl => rfl
  | symm f g h ih =>
    have hh := increment_fence hL hB heL h
    exact (ih (hh.symm ▸ ht)).symm
  | trans f g k h₁ h₂ ih₁ ih₂ =>
    have hh := increment_fence hL hB heL h₁
    exact (ih₁ ht).trans (ih₂ (hh ▸ ht))

include hB heL heB in
/-- Complete unbased classification in terms of the canonical integer increment.
At either maximal winding, the equivalence class is a singleton. -/
theorem classification (f g : Crown L →o Crown B) :
    Fence f g ↔ increment hL f=increment hL g ∧
      ((-L < increment hL f ∧ increment hL f < L) ∨ f=g) := by
  have hb := increment_bounds hL hB heL heB f
  constructor
  · intro hh
    refine ⟨increment_fence hL hB heL hh,?_⟩
    by_cases hs : -L < increment hL f ∧ increment hL f < L
    · exact Or.inl hs
    · exact Or.inr (saturated_fence hL hB heL heB (by omega) hh)
  · rintro ⟨hh,hs|rfl⟩
    · exact strict_class hL hB heL heB hh hs
    · exact Fence.refl _

include hB heL heB in
theorem topological_classification (f g : Crown L →o Crown B) :
    (asContinuous f).Homotopic (asContinuous g) ↔ increment hL f=increment hL g ∧
      ((-L < increment hL f ∧ increment hL f < L) ∨ f=g) :=
  fence_iff_homotopic.symm.trans (classification hL hB heL heB f g)

end FiniteCircle
