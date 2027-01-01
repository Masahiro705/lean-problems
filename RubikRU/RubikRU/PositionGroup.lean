import RubikRU.Model
import Mathlib.Data.Fintype.Perm

namespace RubikRU
open Equiv
noncomputable section

/-- The five perfect matchings form a 1-factorization of K6.
A position permutation is accompanied by its induced color permutation. -/
def colorGroup : Subgroup (Perm (Fin 6) × Perm (Fin 5)) where
  carrier := {g | ∀ i j : Fin 6, i ≠ j → color (g.1 i) (g.1 j) = g.2 (color i j)}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb i j hij
    change color (a.1 (b.1 i)) (a.1 (b.1 j)) = a.2 (b.2 (color i j))
    rw [ha _ _ (fun h => hij (b.1.injective h)), hb i j hij]
  inv_mem' := by
    intro a ha i j hij
    have h := ha (a.1⁻¹ i) (a.1⁻¹ j) (fun h => hij ((a.1⁻¹).injective h))
    change color (a.1⁻¹ i) (a.1⁻¹ j) = a.2⁻¹ (color i j)
    apply a.2.injective
    simpa using h.symm

abbrev H := colorGroup

def hPos : H →* Perm (Fin 6) where
  toFun g := g.val.1
  map_one' := rfl
  map_mul' _ _ := rfl

def hColor : H →* Perm (Fin 5) where
  toFun g := g.val.2
  map_one' := rfl
  map_mul' _ _ := rfl

theorem h_compat (g : H) (i j : Fin 6) (h : i ≠ j) :
    color (hPos g i) (hPos g j) = hColor g (color i j) := g.property i j h

theorem color_kernel (g : H) (hg : hColor g = 1) : g = 1 := by
  let x : Fin 6 := hPos g 0
  have hcan (i : Fin 6) : hPos g i = candidate x i := by
    by_cases hi : i=0
    · subst i; exact (candidate_spec x 0).1.symm
    · have hcomp := h_compat g 0 i (Ne.symm hi)
      rw [hg] at hcomp
      have hc := (candidate_spec x i).2 hi
      exact color_unique x (hPos g i) (candidate x i)
        (fun h => hi ((hPos g).injective h).symm) (Ne.symm hc.1)
        (by simpa [x, hc.2] using hcomp)
  have hx : x = 0 := by
    by_contra hh
    obtain ⟨i,j,hij,hbad⟩ := candidate_bad x hh
    apply hbad
    rw [← hcan i, ← hcan j, h_compat g i j hij, hg]
    rfl
  apply Subtype.ext
  apply Prod.ext
  · apply Equiv.ext
    intro i
    change hPos g i = i
    rw [hcan, hx, candidate_zero]
  · exact hg

theorem color_hom_injective : Function.Injective hColor := by
  intro a b h
  have h' : hColor (a*b⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  exact mul_inv_eq_one.mp (color_kernel _ h')

theorem color_zero_edges (c : Fin 5) :
    color 0 ⟨c.val+1, by omega⟩ = c := by
  revert c
  decide +kernel

theorem hPos_injective : Function.Injective hPos := by
  intro a b hab
  apply color_hom_injective
  apply Equiv.ext
  intro c
  let j : Fin 6 := ⟨c.val+1, by omega⟩
  have hj : (0:Fin 6) ≠ j := by intro h; have := congrArg Fin.val h; simp [j] at this
  have ha := h_compat a 0 j hj
  have hb := h_compat b 0 j hj
  rw [hab] at ha
  rw [show color 0 j = c from color_zero_edges c] at ha hb
  exact ha.symm.trans hb

def posPerm (p : Fin 120) : Perm (Fin 6) :=
  Equiv.ofBijective (posAt p) ((Finite.injective_iff_bijective).mp (posAt_inj p))

def colorPerm (p : Fin 120) : Perm (Fin 5) :=
  Equiv.ofBijective (colorAt p) ((Finite.injective_iff_bijective).mp (colorAt_inj p))

def posIndex (p : Fin 120) : H := ⟨(posPerm p,colorPerm p), pos_color p⟩

theorem posIndex_pos (p : Fin 120) (i : Fin 6) : hPos (posIndex p) i = posAt p i := rfl
theorem posIndex_color (p : Fin 120) (i : Fin 5) : hColor (posIndex p) i = colorAt p i := rfl

theorem colorData_bound (p : Fin 120) : colorData[p.val]?.getD 0 < 3125 := by
  revert p; decide +kernel

theorem colorData_inj (p q : Fin 120) (h : colorData[p.val]?.getD 0 = colorData[q.val]?.getD 0) : p=q := by
  have hn : colorData.toList.Nodup := by decide +kernel
  have hp : p.val < colorData.toList.length := by simpa [colorData] using p.isLt
  have hq : q.val < colorData.toList.length := by simpa [colorData] using q.isLt
  have hh : colorData.toList[p.val] = colorData.toList[q.val] := by
    simpa [Array.getElem?_eq_getElem (show p.val < colorData.size by simpa [colorData] using p.isLt),
      Array.getElem?_eq_getElem (show q.val < colorData.size by simpa [colorData] using q.isLt)] using h
  exact Fin.ext (hn.getElem_inj_iff.mp hh)

theorem colorPerm_inj : Function.Injective colorPerm := by
  intro p q h
  have h0 := congrArg (fun g : Perm (Fin 5) => (g 0).val) h
  have h1 := congrArg (fun g : Perm (Fin 5) => (g 1).val) h
  have h2 := congrArg (fun g : Perm (Fin 5) => (g 2).val) h
  have h3 := congrArg (fun g : Perm (Fin 5) => (g 3).val) h
  have h4 := congrArg (fun g : Perm (Fin 5) => (g 4).val) h
  change digit 5 (colorData[p.val]?.getD 0) 0 = digit 5 (colorData[q.val]?.getD 0) 0 at h0
  change digit 5 (colorData[p.val]?.getD 0) 1 = digit 5 (colorData[q.val]?.getD 0) 1 at h1
  change digit 5 (colorData[p.val]?.getD 0) 2 = digit 5 (colorData[q.val]?.getD 0) 2 at h2
  change digit 5 (colorData[p.val]?.getD 0) 3 = digit 5 (colorData[q.val]?.getD 0) 3 at h3
  change digit 5 (colorData[p.val]?.getD 0) 4 = digit 5 (colorData[q.val]?.getD 0) 4 at h4
  norm_num [digit] at h0 h1 h2 h3 h4
  apply colorData_inj
  have hp := colorData_bound p
  have hq := colorData_bound q
  omega

theorem colorPerm_bij : Function.Bijective colorPerm := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨colorPerm_inj, by rw [Fintype.card_perm]; norm_num⟩

theorem color_hom_bij : Function.Bijective hColor := by
  refine ⟨color_hom_injective,?_⟩
  intro g
  obtain ⟨p,hp⟩ := colorPerm_bij.2 g
  exact ⟨posIndex p,hp⟩

def colorGroupIso : H ≃* Perm (Fin 5) := MulEquiv.ofBijective hColor color_hom_bij

theorem posIndex_bij : Function.Bijective posIndex := by
  constructor
  · intro p q h
    exact colorPerm_inj (congrArg hColor h)
  · intro g
    obtain ⟨p,hp⟩ := colorPerm_bij.2 (hColor g)
    exact ⟨p,color_hom_injective hp⟩

def positionEquiv : Fin 120 ≃ H := Equiv.ofBijective posIndex posIndex_bij

theorem posIndex_zero : posIndex 0 = 1 := by
  apply hPos_injective
  apply Equiv.ext
  intro i
  exact pos_solved i

theorem hPos_transition (m : Fin 6) (p : Fin 120) :
    hPos (posIndex ⟨posNext m p,posNext_lt m p⟩) =
      hPos (posIndex ⟨posNext m 0,posNext_lt m 0⟩) * hPos (posIndex p) := by
  apply Equiv.ext
  intro i
  change posAt (posNext m p) i = posAt (posNext m 0) (posAt p i)
  rw [pos_transition m p i]
  exact (by simpa [pos_solved] using (pos_transition m (0 : Fin 120) (posAt p i)).symm)

end
end RubikRU
