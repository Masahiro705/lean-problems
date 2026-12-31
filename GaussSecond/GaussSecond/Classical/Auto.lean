import GaussSecond.Classical.Base
import Mathlib.NumberTheory.Pell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Proper automorphisms and reflection classes

Every proper automorphism of a properly primitive binary form is given by
a norm-one Pell solution. Conjugating a reflection by a proper automorphism
changes its parameter by a square. We record representatives modulo squares
including both signs for positive nonsquare determinant.
-/

namespace GaussSecond.ClassicalProof

open Pell

variable {D : ℤ}

private theorem pell_index {g : Solution₁ D} (hg : IsFundamental g) (w : Solution₁ D) :
    ∃ k : ℤ, w ^ 2 = g ^ (k*2) := by
  obtain ⟨k, hk⟩ := hg.eq_zpow_or_neg_zpow w
  refine ⟨k, ?_⟩
  rw [zpow_mul]
  rcases hk with rfl | rfl <;> simp

private theorem pell_pos {g : Solution₁ D} (hg : IsFundamental g) :
    ∃ rep : Fin 4 → Solution₁ D, ∀ z : Solution₁ D, ∃! i, ∃ w, z = rep i * w^2 := by
  let rep (i : Fin 4) : Solution₁ D :=
    if i.val < 2 then g ^ ((i.val : ℤ) % 2) else -g ^ ((i.val : ℤ) % 2)
  refine ⟨rep, fun z => ?_⟩
  obtain ⟨n, h|h⟩ := hg.eq_zpow_or_neg_zpow z
  · let i : Fin 4 := ⟨(n % 2).toNat, by omega⟩
    refine ⟨i, ⟨g^(n/2), ?_⟩, ?_⟩
    · have he : n = (i.val : ℤ) % 2 + n/2 * 2 := by dsimp [i]; omega
      rw [h, show rep i = g ^ ((i.val : ℤ) % 2) from ite_eq_left (by dsimp [i]; omega)]
      conv_lhs => rw [he]
      rw [zpow_add, zpow_mul]
      simp
    · rintro j ⟨w,hw⟩
      obtain ⟨k,hk⟩ := pell_index hg w
      rw [h,hk] at hw
      unfold rep at hw
      split at hw
      · rw [← zpow_add] at hw
        have he := hg.y_strictMono.injective (congrArg Solution₁.y hw)
        apply Fin.ext
        dsimp [i]
        omega
      · rw [neg_mul, ← zpow_add] at hw
        exact (hg.zpow_ne_neg_zpow hw).elim
  · let i : Fin 4 := ⟨(n % 2).toNat + 2, by omega⟩
    refine ⟨i, ⟨g^(n/2), ?_⟩, ?_⟩
    · have he : n = (i.val : ℤ) % 2 + n/2 * 2 := by dsimp [i]; omega
      rw [h, show rep i = -g ^ ((i.val : ℤ) % 2) from ite_eq_right (by dsimp [i]; omega)]
      conv_lhs => rw [he]
      rw [zpow_add, zpow_mul, neg_mul]
      simp
    · rintro j ⟨w,hw⟩
      obtain ⟨k,hk⟩ := pell_index hg w
      rw [h,hk] at hw
      unfold rep at hw
      split at hw
      · rw [← zpow_add] at hw
        exact (hg.zpow_ne_neg_zpow hw.symm).elim
      · rw [neg_mul, ← zpow_add, neg_inj] at hw
        have he := hg.y_strictMono.injective (congrArg Solution₁.y hw)
        apply Fin.ext
        dsimp [i]
        omega

theorem pell_negative (hd : D < -1) (z : Solution₁ D) : z = 1 ∨ z = -1 := by
  apply Solution₁.eq_one_or_neg_one_iff_y_eq_zero.mpr
  by_contra hy
  have hy' : 1 ≤ z.y ^ 2 := by
    rcases lt_or_gt_of_ne hy with h | h <;> nlinarith
  have : 2 ≤ -D * z.y ^ 2 :=
    (show 2 ≤ -D * 1 by omega).trans (mul_le_mul_of_nonneg_left hy' (by omega))
  nlinarith [z.prop, sq_nonneg z.x]

private theorem pell_neg (hd : D < -1) :
    ∃ rep : Fin 2 → Solution₁ D, ∀ z : Solution₁ D, ∃! i, ∃ w, z = rep i * w^2 := by
  let rep (i : Fin 2) : Solution₁ D := if i.val = 0 then 1 else -1
  have hw (w : Solution₁ D) : w^2 = 1 := by
    rcases pell_negative hd w with rfl | rfl <;> simp
  refine ⟨rep, fun z => ?_⟩
  rcases pell_negative hd z with rfl | rfl
  · refine ⟨0, ⟨1, by simp [rep]⟩, ?_⟩
    rintro i ⟨w,he⟩
    rw [hw, mul_one] at he
    apply Fin.ext
    unfold rep at he
    split at he
    · assumption
    · have := congrArg Solution₁.x he
      simp at this
  · refine ⟨1, ⟨1, by simp [rep]⟩, ?_⟩
    rintro i ⟨w,he⟩
    rw [hw, mul_one] at he
    apply Fin.ext
    unfold rep at he
    split at he
    · have := congrArg Solution₁.x he
      simp at this
    · change i.val = 1
      omega

/-- At determinant −1 the order-four automorphism identifies opposite
reflections. Their two classes are detected by which coordinate vanishes. -/
private theorem pell_gaussian :
    ∃ rep : Fin 2 → Solution₁ (-1), ∀ z : Solution₁ (-1), ∃! i, ∃ w, z = rep i * w^2 := by
  let I : Solution₁ (-1) := Solution₁.mk 0 1 (by decide)
  have hi : I^2 = -1 := by
    apply Solution₁.ext <;> simp [I,sq]
  let rep (j : Fin 2) : Solution₁ (-1) := if j.val = 0 then 1 else I
  have hw (w : Solution₁ (-1)) : (w^2).y = 0 := by
    rcases Solution₁.eq_zero_of_d_neg (by decide) w with h|h <;> simp [sq,h]
  have hrep (z : Solution₁ (-1)) (j : Fin 2) (w : Solution₁ (-1))
      (hz : z = rep j * w^2) : z.y = 0 ↔ j.val = 0 := by
    unfold rep at hz
    split at hz
    · rw [hz,one_mul,hw]
      simp_all only
    · have hne : (w^2).x ≠ 0 := by
        intro h
        have hs := (w^2).prop
        rw [hw,h] at hs
        norm_num at hs
      rw [hz,Solution₁.y_mul,hw]
      simp [I,hne]; intro hj; subst j; contradiction
  refine ⟨rep, fun z => ?_⟩
  by_cases hy : z.y = 0
  · refine ⟨0,?_,?_⟩
    · rcases Solution₁.eq_one_or_neg_one_iff_y_eq_zero.mpr hy with h|h
      · exact ⟨1, by simp [rep,h]⟩
      · exact ⟨I, by simp [rep,h,hi]⟩
    · rintro j ⟨w,h⟩
      exact Fin.ext ((hrep z j w h).mp hy)
  · refine ⟨1,?_,?_⟩
    · have hx := (Solution₁.eq_zero_of_d_neg (by decide) z).resolve_right hy
      have hs := z.prop
      rw [hx] at hs
      have hh : z.y = 1 ∨ z.y = -1 := by
        have hh : z.y^2 = 1 := by linarith
        exact sq_eq_one_iff.mp hh
      rcases hh with h|h
      · exact ⟨1, by apply Solution₁.ext <;> simp [rep,I,hx,h]⟩
      · exact ⟨I, by rw [hi]; apply Solution₁.ext <;> simp [rep,I,hx,h]⟩
    · rintro j ⟨w,h⟩
      have : j.val ≠ 0 := (hrep z j w h).not.mp hy
      apply Fin.ext
      change j.val = 1
      omega

/-- There are four square classes of proper automorphisms in the indefinite
case and two in the definite case (including determinant −1). -/
theorem pell_reps (hns : ∀ z : ℤ, z^2 ≠ D) :
    ∃ rep : Fin (if 0 < D then 4 else 2) → Solution₁ D,
      ∀ z : Solution₁ D, ∃! i, ∃ w, z = rep i * w^2 := by
  generalize hh : (if 0 < D then 4 else 2 : ℕ) = n
  split at hh <;> subst n
  next hd =>
    obtain ⟨g,hg⟩ := IsFundamental.exists_of_not_isSquare hd (by
      rintro ⟨x,h⟩
      exact hns x ((sq x).trans h.symm))
    exact pell_pos hg
  next hd =>
    have h0 := hns 0
    norm_num at h0
    rcases eq_or_ne D (-1) with rfl|h
    · exact pell_gaussian
    · exact pell_neg (by omega)


namespace Form

/-- The integral norm-one automorphism of a binary form. -/
def auto (f : Form) (z : Solution₁ f.disc) : M :=
  ⟨z.x - f.b*z.y, -f.c*z.y, f.a*z.y, z.x + f.b*z.y⟩

@[simp] theorem auto_one (f : Form) : f.auto 1 = 1 := by simp [auto, M.one_def]

theorem auto_mul (f : Form) (z w : Solution₁ f.disc) :
    f.auto (z*w) = f.auto z * f.auto w := by
  simp only [auto, M.mul_def, Solution₁.x_mul, Solution₁.y_mul]
  congr 1 <;> unfold disc <;> ring

@[simp] theorem auto_det (f : Form) (z : Solution₁ f.disc) : (f.auto z).det = 1 := by
  have h := z.prop
  unfold M.det auto
  change z.x^2 - (f.b^2 - f.a*f.c)*z.y^2 = 1 at h
  linear_combination h

@[simp] theorem auto_act (f : Form) (z : Solution₁ f.disc) : f.act (f.auto z) = f := by
  have h := z.prop
  change z.x^2 - (f.b^2 - f.a*f.c)*z.y^2 = 1 at h
  apply Form.ext <;> simp only [act,auto]
  · linear_combination f.a*h
  · linear_combination f.b*h
  · linear_combination f.c*h

theorem auto_inj (f : Form) (hn : ∀ z : ℤ, z^2 ≠ f.disc) : Function.Injective f.auto := by
  intro z w he
  have hy := mul_left_cancel₀ (f.a_ne hn) (show f.a*z.y = f.a*w.y from congrArg M.t he)
  have hx : z.x - f.b*z.y = w.x - f.b*w.y := congrArg M.r he
  exact Solution₁.ext (by rw [hy] at hx; linarith) hy

/-- The four coordinates of the Gram matrix identity, after multiplication
by the adjugate on the left. -/
private theorem gram (f : Form) (m : M) (he : f.act m = f) :
    m.det*(f.a*m.r + f.b*m.t) = m.u*f.a - m.t*f.b ∧
    m.det*(f.b*m.r + f.c*m.t) = -m.s*f.a + m.r*f.b ∧
    m.det*(f.a*m.s + f.b*m.u) = m.u*f.b - m.t*f.c ∧
    m.det*(f.b*m.s + f.c*m.u) = -m.s*f.b + m.r*f.c := by
  have ha := congrArg Form.a he
  have hb := congrArg Form.b he
  have hc := congrArg Form.c he
  simp only [act] at ha hb hc
  unfold M.det
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination m.u*ha - m.t*hb
  · linear_combination -m.s*ha + m.r*hb
  · linear_combination m.u*hb - m.t*hc
  · linear_combination -m.s*hb + m.r*hc

/-- The inverse parametrization uses primitivity to recover an integral y
from the three products a y, 2 b y, c y. -/
theorem auto_surj (f : Form) (hn : ∀ z : ℤ, z^2 ≠ f.disc) (hp : f.prim)
    (m : M) (hd : m.det = 1) (he : f.act m = f) : ∃ z, f.auto z = m := by
  obtain ⟨hr,ht,_,_⟩ := gram f m he
  rw [hd,one_mul] at hr ht
  obtain ⟨i,j,k,hp⟩ := hp
  let y := i*m.t + j*(m.u-m.r) - k*m.s
  have ha : f.a*y = m.t := by
    unfold y
    linear_combination m.t*hp - j*hr - k*ht
  have hb : 2*f.b*y = m.u-m.r := by
    apply mul_left_cancel₀ (f.a_ne hn)
    linear_combination 2*f.b*ha + hr
  have hc : -f.c*y = m.s := by
    apply mul_left_cancel₀ (f.a_ne hn)
    linear_combination -f.c*ha - ht
  let x := m.r + f.b*y
  have h₁ : x - f.b*y = m.r := add_sub_cancel_right _ _
  have h₂ : x + f.b*y = m.u := by unfold x; linarith
  have hsol : x^2 - f.disc*y^2 = 1 := by
    have hdet : (x-f.b*y)*(x+f.b*y) - (-f.c*y)*(f.a*y) = 1 := by
      rw [h₁,h₂,ha,hc]
      exact hd
    unfold disc
    linear_combination hdet
  exact ⟨Solution₁.mk x y hsol, M.ext h₁ hc ha h₂⟩

/-- Improper isometries act by inversion on the proper automorphisms. -/
theorem auto_reflect (f : Form) (R : M) (hd : R.det = -1) (he : f.act R = f)
    (z : Solution₁ f.disc) : R * f.auto z = f.auto z⁻¹ * R := by
  obtain ⟨hr,ht,hs,hu⟩ := gram f R he
  rw [hd,neg_one_mul] at hr ht hs hu
  apply M.ext <;> simp only [M.mul_def,auto,Solution₁.x_inv,Solution₁.y_inv]
  · linear_combination z.y*ht
  · linear_combination z.y*hu
  · linear_combination -z.y*hr
  · linear_combination -z.y*hs

end Form
end GaussSecond.ClassicalProof
