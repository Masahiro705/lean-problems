import Mathlib.Tactic.LinearCombination
import FiniteCircle.Lift
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace FiniteCircle

theorem period_mul {x : ℤ → ℤ} {L P : ℤ} (hp : Period L P x) (i k : ℤ) :
    x (i+k*L)=x i+k*P := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show i+(k+1)*L=i+k*L+L by ring,hp,ih]
    ring
  | pred k ih =>
    have h := hp (i+(-(k:ℤ)-1)*L)
    rw [show i+(-(k:ℤ)-1)*L+L=i+(-(k:ℤ))*L by ring,ih] at h
    linarith

theorem period_mod {x : ℤ → ℤ} {L P : ℤ} (hp : Period L P x) (i : ℤ) :
    x i=x (i%L)+(i/L)*P := by
  calc
    x i = x (i%L+(i/L)*L) := by rw [mul_comm (i/L) L,Int.emod_add_mul_ediv]
    _ = _ := period_mul hp _ _

theorem congruent_shift {x : ℤ → ℤ} {L P i j : ℤ} (hp : Period L P x)
    (h : j%L=i%L) : x j=x i+(j/L-i/L)*P := by
  rw [period_mod hp i,period_mod hp j,h]
  ring

theorem congruent_index {L i j : ℤ} (h : j%L=i%L) :
    j=i+(j/L-i/L)*L := by
  have h₁ := Int.emod_add_mul_ediv i L
  have h₂ := Int.emod_add_mul_ediv j L
  rw [h] at h₂
  linear_combination h₁-h₂

def drop (L : ℤ) (i : ℤ) (x : ℤ → ℤ) (j : ℤ) :=
  if j%L=i%L then x j-1 else x j

theorem drop_period {L P i : ℤ} {x : ℤ → ℤ} (hp : Period L P x) :
    Period L P (drop L i x) := by
  intro j
  simp only [drop,Int.add_emod_right]
  rw [hp j]
  split <;> omega

theorem shift_sink {L P i j : ℤ} {x : ℤ → ℤ}
    (hL : L%2=0) (hP : P%2=0) (hp : Period L P x)
    (h : j%L=i%L) (hl : ¬ BlockLeft i (x i) (x (i-1)))
    (hr : ¬ BlockRight i (x i) (x (i+1))) :
    ¬ BlockLeft j (x j) (x (j-1)) ∧ ¬ BlockRight j (x j) (x (j+1)) := by
  let k := j/L-i/L
  have hj : j=i+k*L := congruent_index h
  have hx₀ := period_mul hp i k
  have hx₁ := period_mul hp (i-1) k
  have hx₂ := period_mul hp (i+1) k
  rw [show i-1+k*L=i+k*L-1 by ring] at hx₁
  rw [show i+1+k*L=i+k*L+1 by ring] at hx₂
  rw [← hj] at hx₀ hx₁ hx₂
  have pL : (k*L)%2=0 := by rw [Int.mul_emod, hL]; simp
  have pP : (k*P)%2=0 := by rw [Int.mul_emod, hP]; simp
  unfold BlockLeft at hl
  unfold BlockRight at hr
  unfold BlockLeft BlockRight
  omega

theorem drop_walk {L P i : ℤ} {x : ℤ → ℤ} (hL : 2 ≤ L) (he : L%2=0)
    (hP : P%2=0) (hp : Period L P x) (hx : Walk x)
    (hl : ¬ BlockLeft i (x i) (x (i-1)))
    (hr : ¬ BlockRight i (x i) (x (i+1))) :
    Walk (drop L i x) := by
  intro j
  have hne : j%L ≠ (j+1)%L := by
    intro hh
    have hh' := congruent_index hh.symm
    have hd : (j/L-(j+1)/L)*L= -1 := by linarith
    have : L ∣ (-1:ℤ) := ⟨j/L-(j+1)/L, by linarith⟩
    have := Int.eq_one_of_dvd_one (by omega : 0≤L) (Int.dvd_neg.mp this)
    omega
  by_cases hj : j%L=i%L
  · have hk : (j+1)%L≠i%L := fun h => hne (hj.trans h.symm)
    simp only [drop,if_pos hj,if_neg hk]
    exact (lower_right (hx j)).mpr (shift_sink he hP hp hj hl hr).2
  · by_cases hk : (j+1)%L=i%L
    · simp only [drop,if_pos hk,if_neg hj]
      have h := (shift_sink he hP hp hk hl hr).1
      rw [show j+1-1=j by ring] at h
      have h' := hx j
      have h'' := @lower_left (j+1) (x (j+1)) (x j) (by simpa using h')
      simpa using h''.mpr h
    · simpa [drop,hj,hk] using hx j

def defect (L : ℤ) (x z : ℤ → ℤ) :=
  ∑ j ∈ Finset.range L.toNat, (x j-z j).toNat

theorem drop_defect {L P i : ℤ} {x z : ℤ → ℤ} (hL : 0 < L)
    (hx : Period L P x) (hz : Period L P z) (hi : z i < x i)
    (hle : ∀ j, z j ≤ x j) :
    (∀ j, z j ≤ drop L i x j) ∧ defect L (drop L i x) z < defect L x z := by
  have hk (j : ℤ) (h : j%L=i%L) : z j < x j := by
    rw [congruent_shift hx h, congruent_shift hz h]
    omega
  constructor
  · intro j
    by_cases h : j%L=i%L
    · simp [drop,h]; have := hk j h; omega
    · simpa [drop,h] using hle j
  · unfold defect
    apply Finset.sum_lt_sum
    · intro j hj
      unfold drop
      split <;> omega
    · let j := (i%L).toNat
      have hj : (j:ℤ)=i%L := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hL))
      have hmem : j ∈ Finset.range L.toNat := by
        have := Int.emod_lt_of_pos i hL
        rw [Finset.mem_range]
        omega
      have hm : (j:ℤ)%L=i%L := by rw [hj,Int.emod_emod]
      refine ⟨j,hmem,?_⟩
      simp only [drop,if_pos hm]
      have := hk j hm
      omega

/-- The relation on integer lifts preserving the increment. -/
def LiftMove (L P : ℤ) (x y : ℤ → ℤ) : Prop :=
  ∃ i, y = drop L i x ∧ Walk x ∧ Walk y ∧ Period L P x ∧ Period L P y

def LiftFence (L P : ℤ) := Relation.EqvGen (LiftMove L P)

theorem descend {x z : ℤ → ℤ} {L P : ℤ} (hL : 2 ≤ L) (he : L%2=0)
    (hP : P%2=0) (hs : -L<P ∧ P<L)
    (hx : Walk x) (hz : Walk z) (hp : Period L P x) (hq : Period L P z)
    (hle : ∀ j, z j ≤ x j) :
    LiftFence L P x z := by
  classical
  induction hm : defect L x z using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases h : x=z
    · subst z; exact Relation.EqvGen.refl _
    have hd : ∃ i, z i < x i := by
      by_contra! hc
      apply h
      funext i
      exact le_antisymm (hc i) (hle i)
    obtain ⟨i,hi,hl,hr⟩ := strict_sink (by omega) hs hx hz hp hle hd
    let y := drop L i x
    have hy := drop_walk hL he hP hp hx hl hr
    have hper : Period L P y := drop_period hp
    obtain ⟨hle',hlt⟩ := drop_defect (by omega : 0<L) hp hq hi hle
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨i,rfl,hx,hy,hp,hper⟩)
      (ih _ (hm ▸ hlt) hy hper hle' rfl)

theorem strict_connected {x y : ℤ → ℤ} {L P : ℤ} (hL : 2 ≤ L) (he : L%2=0)
    (hP : P%2=0) (hs : -L<P ∧ P<L)
    (hx : Walk x) (hy : Walk y) (hp : Period L P x) (hq : Period L P y) :
    LiftFence L P x y :=
  Relation.EqvGen.trans _ _ _
    (descend hL he hP hs hx (walk_min hx hy) hp (period_min hp hq) (fun _ => min_le_left ..))
    (Relation.EqvGen.symm _ _
      (descend hL he hP hs hy (walk_min hx hy) hq (period_min hp hq) (fun _ => min_le_right ..)))

end FiniteCircle
