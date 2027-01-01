import FiniteCircle.Endpoints

namespace FiniteCircle

/-- A single initial run of P steps, followed by a pause for the spare steps. -/
def ramp (L P i : ℤ) : ℤ := (i/L)*P + min (i%L) P

theorem ramp_period {L P : ℤ} (hL : 0<L) : Period L P (ramp L P) := by
  intro i
  unfold ramp
  rw [Int.add_ediv_of_dvd_right (dvd_refl L), Int.ediv_self (ne_of_gt hL),Int.add_emod_right]
  ring

theorem ramp_walk {L P : ℤ} (hL : 2≤L) (hP : 0≤P ∧ P≤L)
    (heL : L%2=0) (heP : P%2=0) : Walk (ramp L P) := by
  intro i
  let r := i%L
  have hr : 0≤r ∧ r<L := ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  have hpar : r%2=i%2 := parity_mod heL i
  have hmul : ((i/L)*P)%2=0 := by rw [Int.mul_emod,heP]; simp
  have hdiv : (i+1)/L=i/L+(if L≤r+1 then 1 else 0) := by
    rw [Int.add_ediv_of_pos (by omega : 0<L)]
    simp [Int.ediv_eq_zero_of_lt (by norm_num : 0≤(1:ℤ)) (by omega : 1<L),
      Int.emod_eq_of_lt (by norm_num : 0≤(1:ℤ)) (by omega : 1<L),r]
  have hmod : (i+1)%L=(r+1)%L := (Int.emod_add_emod ..).symm
  by_cases hh : L≤r+1
  · have hr' : r+1=L := by omega
    rw [if_pos hh] at hdiv
    rw [hr',Int.emod_self] at hmod
    unfold ramp
    rw [hdiv,hmod,min_eq_left hP.1]
    change Edge i ((i/L)*P+min r P) ((i/L+1)*P+0)
    rw [add_mul,one_mul,add_zero]
    by_cases hp : P≤r
    · rw [min_eq_right hp]
      exact Or.inl rfl
    · have hp' : P=L := by omega
      rw [min_eq_left (by omega : r≤P)]
      apply edge_of_bounds <;> omega
  · rw [if_neg hh,add_zero] at hdiv
    rw [Int.emod_eq_of_lt (by omega : 0≤r+1) (by omega : r+1<L)] at hmod
    unfold ramp
    rw [hdiv,hmod]
    change Edge i ((i/L)*P+min r P) ((i/L)*P+min (r+1) P)
    by_cases hp : P≤r
    · rw [min_eq_right hp,min_eq_right (by omega : P≤r+1)]
      exact Or.inl rfl
    · rw [min_eq_left (by omega : r≤P),min_eq_left (by omega : r+1≤P)]
      apply edge_of_bounds <;> omega

theorem walk_neg {x : ℤ → ℤ} (hx : Walk x) : Walk (fun i => -x i) := by
  intro i
  have h := hx i
  unfold Edge at h ⊢
  dsimp
  omega

theorem walk_translate {x : ℤ → ℤ} (hx : Walk x) {a : ℤ} (ha : a%2=0) :
    Walk (fun i => a+x i) := by
  intro i
  have h := hx i
  unfold Edge at h ⊢
  dsimp
  omega

def representative (L P : ℤ) : ℤ → ℤ :=
  if 0≤P then ramp L P else fun i => -ramp L (-P) i

theorem representative_period {L P : ℤ} (hL : 0<L) :
    Period L P (representative L P) := by
  unfold representative
  split
  · exact ramp_period hL
  · intro i
    change -ramp L (-P) (i+L) = -ramp L (-P) i + P
    rw [ramp_period hL i]
    ring

theorem representative_walk {L P : ℤ} (hL : 2≤L) (hP : -L≤P ∧ P≤L)
    (heL : L%2=0) (heP : P%2=0) : Walk (representative L P) := by
  unfold representative
  split
  · exact ramp_walk hL (by omega) heL heP
  · exact walk_neg (ramp_walk hL (by omega) heL (by omega))

@[simp] theorem representative_zero {L P : ℤ} (hL : 0<L) :
    representative L P 0=0 := by
  unfold representative ramp
  split <;> simp <;> omega

variable {L B : ℤ} (hL : 0<L) (hB : 4≤B) (heL : L%2=0) (heB : B%2=0)

def mapOfIncrement (P : ℤ) (hp : B ∣ P) (hb : -L≤P ∧ P≤L) :
    Crown L →o Crown B :=
  project hL (by omega : 0<B) heL heB hp (representative L P)
    (representative_walk (by omega) hb heL (even_increment heB hp)) (representative_period hL)

theorem mapOfIncrement_increment (P : ℤ) (hp : B ∣ P) (hb : -L≤P ∧ P≤L) :
    increment hL (mapOfIncrement hL hB heL heB P hp hb)=P :=
  increment_project hL hB heL heB hp ..

include hB heL heB in
/-- All allowable traversals occur, including zero and both saturated signs. -/
theorem exists_increment (P : ℤ) :
    (∃ f : Crown L →o Crown B, increment hL f=P) ↔ B ∣ P ∧ -L≤P ∧ P≤L := by
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨increment_dvd hL hB heL f,increment_bounds hL hB heL heB f⟩
  · rintro ⟨hp,hb⟩
    exact ⟨mapOfIncrement hL hB heL heB P hp hb,mapOfIncrement_increment hL hB heL heB P hp hb⟩

def mapOfSeed (s a : ℤ) (hs : s=1 ∨ s= -1) (ha : a%2=0) (h : B ∣ L) :
    Crown L →o Crown B :=
  project hL (by omega : 0<B) heL heB
    (dvd_mul_of_dvd_right h s) (fun i => a+s*i)
    (by intro i; unfold Edge; rcases hs with rfl|rfl <;> right <;> simp <;> omega)
    (by intro i; ring)

theorem mapOfSeed_increment (s a : ℤ) (hs : s=1 ∨ s= -1) (ha : a%2=0) (h : B ∣ L) :
    increment hL (mapOfSeed hL hB heL heB s a hs ha h)=s*L :=
  increment_project hL hB heL heB (dvd_mul_of_dvd_right h s) ..

theorem mapOfSeed_value (s a : ℤ) (hs : s=1 ∨ s= -1) (ha : a%2=0) (h : B ∣ L)
    (hb : 0≤a ∧ a<B) :
    values hL (mapOfSeed hL hB heL heB s a hs ha h) 0=a := by
  change (a+s*((0:ℤ)%L))%B=a
  simp [Int.emod_eq_of_lt hb.1 hb.2]

end FiniteCircle
