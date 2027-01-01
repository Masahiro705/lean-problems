import RubikRU.PositionWords

namespace RubikRU
open scoped BigOperators
noncomputable section

def posWord (p : Fin 120) : List (Fin 6) := posWords[p.val]?.getD []

theorem pos_word_allowed (p : Fin 120) : allowed 4 (posWord p) := by
  -- Avoid a decidability instance over arbitrary lists and use the explicit
  -- checked bounded list predicate instead.
  have hc : ((posWord p).all fun m => decide (m.val < 4)) = true := by
    revert p
    decide +kernel
  intro m hm
  exact of_decide_eq_true (List.all_eq_true.mp hc _ hm)

theorem pos_word_reaches (p : Fin 120) : (walk solved (posWord p)).1 = p := by
  revert p
  decide +kernel

theorem position_lift (p : H) : ∃ g : Cube, g ∈ generated ∧ g.right=p := by
  obtain ⟨i,rfl⟩ := positionEquiv.surjective p
  let s := walk solved (posWord i)
  refine ⟨stateGroup s,walk_group_mem _ (pos_word_allowed i) solved (by rw [stateGroup_solved]; exact generated.one_mem),?_⟩
  change posIndex s.1 = posIndex i
  rw [pos_word_reaches]

theorem position_two_transitive (i j : Fin 6) (hij : i ≠ j) :
    ∃ p : Fin 120, posAt p 3 = i ∧ posAt p 4 = j := by
  revert i j
  decide +kernel

def pairTwist (i j : Fin 6) : T :=
  ⟨fun x => (if x=i then 1 else 0) - (if x=j then 1 else 0), by
    change (∑ x : Fin 6, ((if x=i then 1 else 0) - (if x=j then 1 else 0))) = (0 : ZMod 3)
    rw [Finset.sum_sub_distrib]
    simp⟩

def pure : Multiplicative T →* Cube := SemidirectProduct.inl

theorem base_twist_mem : pure (Multiplicative.ofAdd (pairTwist 3 4)) ∈ generated := by
  have h := walk_group_mem twistWord (by
    intro m hm
    have hc : (twistWord.all fun m => decide (m.val<4))=true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hc _ hm)) solved (by rw [stateGroup_solved]; exact generated.one_mem)
  rw [twist_word] at h
  have he : stateGroup ((0,189) : State) = pure (Multiplicative.ofAdd (pairTwist 3 4)) := by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      apply Subtype.ext
      funext i
      change twAt 189 i = (if i=3 then 1 else 0) - (if i=4 then 1 else 0)
      rw [twist_word_coordinates]
      fin_cases i <;> decide +kernel
    · exact posIndex_zero
  exact he ▸ h

theorem conjugate_pure (g : Cube) (t : Multiplicative T) :
    g*pure t*g⁻¹ = pure (twistAction g.right t) := by
  apply SemidirectProduct.ext
  · simp only [pure, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.mul_right, SemidirectProduct.right_inl, SemidirectProduct.inv_left, mul_one]
    rw [show twistAction g.right (twistAction g.right⁻¹ g.left⁻¹) = g.left⁻¹ by
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]]
    exact mul_comm g.left _ ▸ mul_inv_cancel_right _ _
  · simp [pure]

theorem perm_pair (g : H) (i j : Fin 6) :
    permuteTwist g (pairTwist i j) = pairTwist (hPos g i) (hPos g j) := by
  apply Subtype.ext
  funext k
  change ((if (hPos g)⁻¹ k=i then 1 else 0) - (if (hPos g)⁻¹ k=j then 1 else 0) : ZMod 3) =
    (if k=hPos g i then 1 else 0) - (if k=hPos g j then 1 else 0)
  have hi : (hPos g)⁻¹ k=i ↔ k=hPos g i := (hPos g).symm_apply_eq
  have hj : (hPos g)⁻¹ k=j ↔ k=hPos g j := (hPos g).symm_apply_eq
  simp only [hi,hj]

theorem pair_twist_mem (i j : Fin 6) (hij : i≠j) :
    pure (Multiplicative.ofAdd (pairTwist i j)) ∈ generated := by
  obtain ⟨p,hp,hq⟩ := position_two_transitive i j hij
  obtain ⟨g,hg,hr⟩ := position_lift (posIndex p)
  have h := generated.mul_mem (generated.mul_mem hg base_twist_mem) (generated.inv_mem hg)
  rw [conjugate_pure] at h
  have he : twistAction g.right (Multiplicative.ofAdd (pairTwist 3 4)) =
      Multiplicative.ofAdd (pairTwist i j) := by
    change Multiplicative.ofAdd (permuteTwist g.right (pairTwist 3 4)) = _
    rw [perm_pair, hr, posIndex_pos, posIndex_pos, hp,hq]
  rwa [he] at h

def kernelPart : AddSubgroup T where
  carrier := {t | pure (Multiplicative.ofAdd t) ∈ generated}
  zero_mem' := by
    change pure (1 : Multiplicative T) ∈ generated
    rw [map_one]
    exact generated.one_mem
  add_mem' := by
    intro a b ha hb
    change pure (Multiplicative.ofAdd (a+b)) ∈ generated
    change pure (Multiplicative.ofAdd a * Multiplicative.ofAdd b) ∈ generated
    rw [map_mul]
    exact generated.mul_mem ha hb
  neg_mem' := by
    intro a ha
    change pure ((Multiplicative.ofAdd a)⁻¹) ∈ generated
    rw [map_inv]
    exact generated.inv_mem ha

theorem twist_span (t : T) :
    (∑ i : Fin 5, (t.val i.castSucc).val • pairTwist i.castSucc (Fin.last 5)) = t := by
  apply twistIso.injective
  funext j
  rw [map_sum]
  simp only [Finset.sum_apply, map_nsmul, Pi.smul_apply]
  change (∑ i : Fin 5, (t.val i.castSucc).val •
    ((if j.castSucc=i.castSucc then 1 else 0) - (if j.castSucc=Fin.last 5 then 1 else 0) : ZMod 3)) = t.val j.castSucc
  simp only [Fin.castSucc_inj, Fin.castSucc_ne_last, if_false, sub_zero, nsmul_eq_mul]
  simp [Finset.mul_sum, ZMod.natCast_zmod_val, eq_comm]

theorem all_pure_mem (t : T) : pure (Multiplicative.ofAdd t) ∈ generated := by
  change t ∈ kernelPart
  rw [← twist_span t]
  apply kernelPart.sum_mem
  intro i _
  apply kernelPart.nsmul_mem
  exact pair_twist_mem _ _ (Fin.castSucc_ne_last i)

-- Second proof of generation: only the 120 positional word witnesses are
-- used, plus the explicit 12-move twist and conjugation/spanning.
theorem structural_generated_eq_top : generated = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨h,hh,hr⟩ := position_lift g.right
  have hright : (g*h⁻¹).right = 1 := by simp [hr]
  have he : pure (g*h⁻¹).left = g*h⁻¹ := by
    apply SemidirectProduct.ext
    · rfl
    · exact hright.symm
  have hm := all_pure_mem (Multiplicative.toAdd (g*h⁻¹).left)
  change pure (g*h⁻¹).left ∈ generated at hm
  rw [he] at hm
  have hh' := generated.mul_mem hm hh
  simpa using hh'

end
end RubikRU
