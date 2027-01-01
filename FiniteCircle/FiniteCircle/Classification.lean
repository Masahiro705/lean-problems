import FiniteCircle.Integrate
import FiniteCircle.Topology

namespace FiniteCircle

variable {L B P : ℤ} (hL : 0<L) (hB : 4≤B) (heL : L%2=0) (heB : B%2=0)

theorem even_increment (heB : B%2=0) (hPB : B ∣ P) : P%2=0 := by
  obtain ⟨k,rfl⟩ := hPB
  rw [Int.mul_emod,heB]
  simp

include hB heL heB in
theorem project_drop (hPB : B ∣ P) {x : ℤ → ℤ} {i : ℤ}
    (hx : Walk x) (hp : Period L P x) (hy : Walk (drop L i x)) :
    Fence (project hL (by omega : 0<B) heL heB hPB x hx hp)
      (project hL (by omega : 0<B) heL heB hPB (drop L i x) hy (drop_period hp)) := by
  have hP := even_increment heB hPB
  have hpar (j : ℤ) (h : j%L=i%L) : x j%2=x i%2 := by
    rw [congruent_shift hp h,Int.add_emod,Int.mul_emod,hP]
    simp
  by_cases h : x i%2=0
  · apply Fence.of_le
    intro j
    change res B (by omega : 0<B) (x j.val) ≤ res B (by omega : 0<B) (drop L i x j.val)
    by_cases hj : j.val%L=i%L
    · rw [drop,if_pos hj]
      right
      simp only [res_val,parity_mod heB,hpar _ hj]
      exact ⟨h,by have := hpar j.val hj; omega,Or.inr (res_sub_one _).symm⟩
    · simp [drop,hj]
  · apply Fence.symm
    apply Fence.of_le
    intro j
    change res B (by omega : 0<B) (drop L i x j.val) ≤ res B (by omega : 0<B) (x j.val)
    by_cases hj : j.val%L=i%L
    · rw [drop,if_pos hj]
      right
      simp only [res_val,parity_mod heB]
      have hh := hpar j.val hj
      exact ⟨by omega,by omega,Or.inl (by rw [res_add_one,sub_add_cancel])⟩
    · simp [drop,hj]

include hB heL heB in
theorem project_fence (hPB : B ∣ P) {x y : ℤ → ℤ} (hf : LiftFence L P x y)
    (hx : Walk x) (hy : Walk y) (hp : Period L P x) (hq : Period L P y) :
    Fence (project hL (by omega : 0<B) heL heB hPB x hx hp)
      (project hL (by omega : 0<B) heL heB hPB y hy hq) := by
  have valid {a b : ℤ → ℤ} (h : LiftFence L P a b) :
      (Walk a ∧ Period L P a) ↔ (Walk b ∧ Period L P b) := by
    induction h with
    | rel a b h => obtain ⟨i,rfl,hx,hy,hp,hq⟩ := h; exact ⟨fun _ => ⟨hy,hq⟩,fun _ => ⟨hx,hp⟩⟩
    | refl => rfl
    | symm a b h ih => exact ih.symm
    | trans a b c h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
  induction hf with
  | rel x y h =>
    obtain ⟨i,rfl,_,_,_,_⟩ := h
    exact project_drop hL hB heL heB hPB hx hp hy
  | refl => exact Fence.refl _
  | symm a b h ih => exact (ih hy hx hq hp).symm
  | trans a b c h₁ h₂ ih₁ ih₂ =>
    obtain ⟨hb,hpb⟩ := (valid h₁).mp ⟨hx,hp⟩
    exact (ih₁ hx hb hp hpb).trans (ih₂ hb hy hpb hq)

include hB heL heB in
theorem step_project (hPB : B ∣ P) {x : ℤ → ℤ}
    (hx : Walk x) (hp : Period L P x) (i : ℤ) :
    steps hL (project hL (by omega : 0<B) heL heB hPB x hx hp) i = x (i+1)-x i := by
  unfold steps values
  rw [project_res,project_res]
  simp only [res_val]
  have h := edge_bounds (hx i)
  apply delta_step hB ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
    ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩ (by omega)
  rw [Int.emod_add_emod,add_sub_cancel]

include hB heL heB in
theorem increment_project (hPB : B ∣ P) {x : ℤ → ℤ} (hx : Walk x) (hp : Period L P x) :
    increment hL (project hL (by omega : 0<B) heL heB hPB x hx hp)=P := by
  let f := project hL (by omega : 0<B) heL heB hPB x hx hp
  have hh : lift hL f = fun i => x i + (values hL f 0-x 0) := by
    apply same_increments
    · intro i
      rw [lift_succ,step_project hL hB heL heB]
      ring
    · simp [lift]
  change increment hL f=P
  unfold increment
  rw [hh]
  have h := hp 0
  rw [zero_add] at h
  simp only
  omega

include hB heL in
theorem comparison_step {f g : Crown L →o Crown B} (hfg : f≤g) (i : ℤ) :
    steps hL g i =
      steps hL f i + delta B (values hL f (i+1)) (values hL g (i+1)) -
        delta B (values hL f i) (values hL g i) := by
  let a := f (res L hL i)
  let b := f (res L hL (i+1))
  let c := g (res L hL i)
  let d := g (res L hL (i+1))
  change delta B c.val d.val = delta B a.val b.val + delta B b.val d.val - delta B a.val c.val
  obtain ⟨hac,hac'⟩ := delta_le hB (hfg (res L hL i))
  obtain ⟨hbd,hbd'⟩ := delta_le hB (hfg (res L hL (i+1)))
  have hab := (step_respects hL hB heL f i).1
  have hcd := (step_respects hL hB heL g i).1
  change (a.val+delta B a.val b.val)%B=b.val at hab
  change (c.val+delta B c.val d.val)%B=d.val at hcd
  change (a.val+delta B a.val c.val)%B=c.val at hac
  change (b.val+delta B b.val d.val)%B=d.val at hbd
  have hmod : (a.val+delta B a.val c.val+delta B c.val d.val)%B =
    (a.val+delta B a.val b.val+delta B b.val d.val)%B := by
    rw [← Int.emod_add_emod,hac,hcd,← Int.emod_add_emod,hab,hbd]
  have d₁ := delta_bound B a.val b.val
  have d₂ := delta_bound B a.val c.val
  have d₃ := delta_bound B b.val d.val
  have d₄ := delta_bound B c.val d.val
  change a=c ∨ (a.val%2=0 ∧ c.val%2=1) at hac'
  change b=d ∨ (b.val%2=0 ∧ d.val%2=1) at hbd'
  have diff : -B < delta B a.val c.val+delta B c.val d.val -
      (delta B a.val b.val+delta B b.val d.val) ∧
      delta B a.val c.val+delta B c.val d.val -
      (delta B a.val b.val+delta B b.val d.val) < B := by
    rcases hac' with h|⟨ha,hc⟩
    · have hh : delta B a.val c.val=0 := by rw [h]; simp [delta]
      omega
    rcases hbd' with h|⟨hb,hd⟩
    · have hh : delta B b.val d.val=0 := by rw [h]; simp [delta]
      omega
    have hab' : a=b := by
      by_cases hi : i%2=0
      · have h : a≤b := f.monotone (res_adjacent_le heL hi)
        rcases h with hh|⟨_,hh,_⟩
        · exact hh
        · change b.val%2=1 at hh; omega
      · have h : b≤a := f.monotone (res_adjacent_ge heL (by omega))
        rcases h with h|⟨_,hh,_⟩
        · exact h.symm
        · change a.val%2=1 at hh; omega
    have hcd' : c=d := by
      by_cases hi : i%2=0
      · have h : c≤d := g.monotone (res_adjacent_le heL hi)
        rcases h with hh|⟨hh,_,_⟩
        · exact hh
        · change c.val%2=0 at hh; omega
      · have h : d≤c := g.monotone (res_adjacent_ge heL (by omega))
        rcases h with h|⟨hh,_,_⟩
        · exact h.symm
        · change d.val%2=0 at hh; omega
    simp [hab',hcd',delta,hB]
    omega
  have heq := mod_inj_small (by omega : 0<B) hmod (by omega) (by omega)
  omega

include hB heL in
theorem increment_comparison {f g : Crown L →o Crown B} (hfg : f≤g) :
    increment hL f=increment hL g := by
  let s : ℤ → ℤ := fun i => delta B (values hL f i) (values hL g i)
  have hs (i : ℤ) : s (i+L)=s i := by simp [s,values_period]
  have hh : lift hL g = fun i => lift hL f i+s i+
      (values hL g 0-values hL f 0-s 0) := by
    apply same_increments
    · intro i
      rw [lift_succ,lift_succ,comparison_step hL hB heL hfg]
      simp only [s]
      ring
    · simp [lift]
  unfold increment
  rw [hh]
  have h := hs 0
  rw [zero_add] at h
  simp only
  omega

include hB heL in
theorem increment_fence {f g : Crown L →o Crown B} (h : Fence f g) :
    increment hL f=increment hL g := by
  induction h with
  | rel _ _ h => exact increment_comparison hL hB heL h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

include hB heL heB in
theorem strict_class {f g : Crown L →o Crown B} (h : increment hL f=increment hL g)
    (hs : -L < increment hL f ∧ increment hL f < L) :
    Fence f g := by
  have hPB := increment_dvd hL hB heL f
  have hp := lift_period hL f
  have hq := lift_period hL g
  rw [← h] at hq
  have hx := lift_walk hL hB heL heB f
  have hy := lift_walk hL hB heL heB g
  have hf := strict_connected (by omega : 2≤L) heL (even_increment heB hPB) hs hx hy hp hq
  have hh := project_fence hL hB heL heB hPB hf hx hy hp hq
  rw [project_lift hL hB heL heB f] at hh
  have hg : project hL (by omega : 0<B) heL heB hPB (lift hL g) hy hq = g := by
    ext a
    change (lift hL g a.val)%B=(g a).val
    rw [lift_res hL hB heL]
    simp only [values,res_self]
  rw [hg] at hh
  exact hh

end FiniteCircle
