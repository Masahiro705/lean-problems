import FiniteCircle.Crown

namespace FiniteCircle

def sumPos (d : ℤ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => sumPos d n + d n

def sumNeg (d : ℤ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => sumNeg d n - d (-(n:ℤ)-1)

def integrate (d : ℤ → ℤ) (a : ℤ) : ℤ → ℤ
  | .ofNat n => a + sumPos d n
  | .negSucc n => a + sumNeg d (n+1)

@[simp] theorem integrate_zero (d : ℤ → ℤ) (a : ℤ) : integrate d a 0=a := by
  simp [integrate,sumPos]

theorem integrate_succ (d : ℤ → ℤ) (a i : ℤ) :
    integrate d a (i+1)=integrate d a i+d i := by
  cases i with
  | ofNat n =>
    rw [show (Int.ofNat n)+1=Int.ofNat (n+1) by rfl]
    simp [integrate,sumPos]
    ring
  | negSucc n =>
    cases n with
    | zero => simp [integrate,sumNeg,sumPos]
    | succ n =>
      rw [show (Int.negSucc (n+1))+1=Int.negSucc n by omega]
      simp only [integrate,sumNeg]
      rw [show -(↑(n+1):ℤ)-1=Int.negSucc (n+1) by omega]
      ring

theorem integrate_period (d : ℤ → ℤ) (a L : ℤ) (hp : ∀ i, d (i+L)=d i) :
    Period L (integrate d a L-a) (integrate d a) := by
  intro i
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [show i+1+L=i+L+1 by ring,integrate_succ,integrate_succ,hp,ih]
    ring
  | pred i ih =>
    have h := integrate_succ d a (-(i:ℤ)-1+L)
    have h' := integrate_succ d a (-(i:ℤ)-1)
    rw [show -(i:ℤ)-1+L+1=-(i:ℤ)+L by ring,hp,ih] at h
    rw [sub_add_cancel] at h'
    linarith

theorem same_increments {x y : ℤ → ℤ} (h : ∀ i, x (i+1)-x i=y (i+1)-y i)
    (h0 : x 0=y 0) : x=y := by
  funext i
  induction i using Int.induction_on with
  | zero => exact h0
  | succ i ih => have hh := h i; omega
  | pred i ih => have hh := h (-(i:ℤ)-1); rw [sub_add_cancel] at hh; omega

/-- The canonical signed displacement between adjacent residues. -/
def delta (B a b : ℤ) := if a=b then 0 else if (a+1)%B=b then 1 else -1

theorem delta_bound (B a b : ℤ) : -1≤delta B a b ∧ delta B a b≤1 := by
  unfold delta; split <;> (try split) <;> omega

theorem mod_inj_small {B a b : ℤ} (hB : 0<B) (h : a%B=b%B) (ha : -B<a-b) (hb : a-b<B) :
    a=b := by
  have hh := congruent_index h
  have hz : B ∣ b-a := ⟨b/B-a/B,by linarith⟩
  have hd := Int.emod_eq_zero_of_dvd hz
  have hnon := Int.emod_nonneg (b-a) (ne_of_gt hB)
  by_cases hc : b-a ≥ 0
  · rw [Int.emod_eq_of_lt hc (by omega)] at hd
    omega
  · have hh : (b-a+B)%B=0 := by rw [Int.add_emod_right,hd]
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hh
    omega

theorem delta_step {B a b d : ℤ} (hB : 4≤B)
    (ha : 0≤a ∧ a<B) (hb : 0≤b ∧ b<B)
    (hd : -1≤d ∧ d≤1) (h : (a+d)%B=b) :
    delta B a b=d := by
  have he : a%B=a := Int.emod_eq_of_lt ha.1 ha.2
  by_cases h₀ : a=b
  · simp [delta,h₀]
    have hh : (a+d)%B=a%B := h.trans (h₀ ▸ he.symm)
    have := mod_inj_small (by omega) hh (by omega) (by omega)
    omega
  · by_cases h₁ : (a+1)%B=b
    · simp [delta,h₀,h₁]
      have hh := mod_inj_small (by omega : 0<B) (h.trans h₁.symm) (by omega) (by omega)
      omega
    · simp [delta,h₀,h₁]
      rcases (show d=-1 ∨ d=0 ∨ d=1 by omega) with rfl|rfl|rfl
      · rfl
      · simp [he] at h; contradiction
      · simp [h₁] at h

variable {L B : ℤ} (hL : 0<L) (hB : 4≤B) (heL : L%2=0) (heB : B%2=0)

def values (f : Crown L →o Crown B) (i : ℤ) : ℤ := (f (res L hL i)).val

def steps (f : Crown L →o Crown B) (i : ℤ) : ℤ :=
  delta B (values hL f i) (values hL f (i+1))

theorem values_bounds (f : Crown L →o Crown B) (i : ℤ) :
    0≤values hL f i ∧ values hL f i<B :=
  ⟨(f _).nonneg,(f _).lt_len⟩

theorem values_period (f : Crown L →o Crown B) (i : ℤ) :
    values hL f (i+L)=values hL f i := by
  unfold values; rw [res_period]

theorem steps_period (f : Crown L →o Crown B) (i : ℤ) :
    steps hL f (i+L)=steps hL f i := by
  unfold steps
  rw [show i+L+1=i+1+L by ring,values_period,values_period]

theorem delta_le {a b : Crown B} (hB : 4≤B) (h : a≤b) :
    (a.val+delta B a.val b.val)%B=b.val ∧
      (a=b ∨ (a.val%2=0 ∧ b.val%2=1)) := by
  have ha := a.nonneg; have ha' := a.lt_len
  have hb := b.nonneg; have hb' := b.lt_len
  rcases h with rfl|⟨hpa,hpb,hr⟩
  · simp [delta,Int.emod_eq_of_lt ha ha']
  · constructor
    · rcases hr with hr|hr
      · rw [delta_step hB ⟨ha,ha'⟩ ⟨hb,hb'⟩ (d:=1) (by omega) hr.symm]
        exact hr.symm
      · have hmod : (a.val+(-1))%B=b.val := by simpa only [sub_eq_add_neg] using hr.symm
        rw [delta_step hB ⟨ha,ha'⟩ ⟨hb,hb'⟩ (d:=-1) (by omega) hmod]
        exact hmod
    · exact Or.inr ⟨hpa,hpb⟩

theorem delta_ge {a b : Crown B} (hB : 4≤B) (h : b≤a) :
    (a.val+delta B a.val b.val)%B=b.val ∧
      (a=b ∨ (a.val%2=1 ∧ b.val%2=0)) := by
  have ha := a.nonneg; have ha' := a.lt_len
  have hb := b.nonneg; have hb' := b.lt_len
  rcases h with rfl|⟨hpb,hpa,hr⟩
  · simp [delta,Int.emod_eq_of_lt ha ha']
  · constructor
    · rcases hr with hr|hr
      · have hmod : (a.val+(-1))%B=b.val := by
          rw [hr,Int.emod_add_emod]
          simpa using Int.emod_eq_of_lt hb hb'
        rw [delta_step hB ⟨ha,ha'⟩ ⟨hb,hb'⟩ (d:=-1) (by omega) hmod]
        exact hmod
      · have hmod : (a.val+1)%B=b.val := by
          rw [hr,Int.emod_add_emod,sub_add_cancel]
          exact Int.emod_eq_of_lt hb hb'
        rw [delta_step hB ⟨ha,ha'⟩ ⟨hb,hb'⟩ (d:=1) (by omega) hmod]
        exact hmod
    · exact Or.inr ⟨hpa,hpb⟩

include hB heL in
theorem step_respects (f : Crown L →o Crown B) (i : ℤ) :
    (values hL f i+steps hL f i)%B=values hL f (i+1) ∧
    (steps hL f i=0 ∨
    (steps hL f i=1 ∨ steps hL f i= -1) ∧
      (values hL f i)%2=i%2) := by
  let a := f (res L hL i)
  let b := f (res L hL (i+1))
  change (a.val+delta B a.val b.val)%B=b.val ∧
    (delta B a.val b.val=0 ∨
    (delta B a.val b.val=1 ∨ delta B a.val b.val= -1) ∧ a.val%2=i%2)
  have hd := delta_bound B a.val b.val
  by_cases hi : i%2=0
  · obtain ⟨hmod,hpar⟩ := delta_le hB (f.monotone (res_adjacent_le heL hi))
    refine ⟨hmod,?_⟩
    rcases hpar with h|⟨h,h'⟩
    · change a=b at h; rw [h]; exact Or.inl (by simp [delta])
    · change a.val%2=0 at h; omega
  · have hi' : i%2=1 := by omega
    obtain ⟨hmod,hpar⟩ := delta_ge hB (f.monotone (res_adjacent_ge heL hi'))
    refine ⟨hmod,?_⟩
    rcases hpar with h|⟨h,h'⟩
    · change a=b at h; rw [h]; exact Or.inl (by simp [delta])
    · change a.val%2=1 at h; omega

def lift (f : Crown L →o Crown B) : ℤ → ℤ :=
  integrate (steps hL f) (values hL f 0)

def increment (f : Crown L →o Crown B) : ℤ := lift hL f L-values hL f 0

theorem lift_succ (f : Crown L →o Crown B) (i : ℤ) :
    lift hL f (i+1)=lift hL f i+steps hL f i := integrate_succ ..

include hB heL in
theorem lift_res (f : Crown L →o Crown B) (i : ℤ) :
    (lift hL f i)%B=values hL f i := by
  induction i using Int.induction_on with
  | zero => simp [lift,Int.emod_eq_of_lt (values_bounds hL f 0).1 (values_bounds hL f 0).2]
  | succ i ih =>
    rw [lift_succ,← Int.emod_add_emod,ih]
    exact (step_respects hL hB heL f i).1
  | pred i ih =>
    have hh := lift_succ hL f (-(i:ℤ)-1)
    rw [sub_add_cancel] at hh
    have hres := (step_respects hL hB heL f (-(i:ℤ)-1)).1
    rw [sub_add_cancel] at hres
    rw [hh] at ih
    have hc : (lift hL f (-(i:ℤ)-1) + steps hL f (-(i:ℤ)-1))%B =
        (values hL f (-(i:ℤ)-1)+steps hL f (-(i:ℤ)-1))%B := ih.trans hres.symm
    exact (Int.emod_add_cancel_right _).mp hc |>.trans
      (Int.emod_eq_of_lt (values_bounds hL f (-(i:ℤ)-1)).1 (values_bounds hL f (-(i:ℤ)-1)).2)

include hB heL heB in
theorem lift_walk (f : Crown L →o Crown B) : Walk (lift hL f) := by
  intro i
  have hs := (step_respects hL hB heL f i).2
  have hp := parity_mod heB (lift hL f i)
  rw [lift_res hL hB heL] at hp
  rw [lift_succ]
  unfold Edge
  omega

theorem lift_period (f : Crown L →o Crown B) : Period L (increment hL f) (lift hL f) :=
  integrate_period _ _ _ (steps_period hL f)

include hB heL in
theorem increment_dvd (f : Crown L →o Crown B) : B ∣ increment hL f := by
  apply Int.dvd_of_emod_eq_zero
  unfold increment
  rw [Int.sub_emod,lift_res hL hB heL]
  have hh := values_period hL f 0
  rw [zero_add] at hh
  rw [hh,Int.emod_eq_of_lt (values_bounds hL f 0).1 (values_bounds hL f 0).2]
  simp

include hB heL heB in
theorem project_lift (f : Crown L →o Crown B) :
    project hL (by omega : 0<B) heL heB (increment_dvd hL hB heL f)
      (lift hL f) (lift_walk hL hB heL heB f) (lift_period hL f) = f := by
  ext a
  change (lift hL f a.val)%B=(f a).val
  rw [lift_res hL hB heL]
  unfold values; rw [res_self]

end FiniteCircle
