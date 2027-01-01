import FiniteCircle.Spaces

/-! Composition before passing to homotopy. The composite of the two lifts
may start on a different sheet. Its increment is nevertheless canonical. -/
namespace FiniteCircle

theorem walk_comp {x y : ℤ → ℤ} (hx : Walk x) (hy : Walk y) :
    Walk (fun i => y (x i)) := by
  intro i
  change Edge i (y (x i)) (y (x (i+1)))
  rcases hx i with h | ⟨h | h, ha, hb⟩
  · exact Or.inl (congrArg y h)
  · rw [h]
    have e := hy (x i)
    unfold Edge at *
    omega
  · rw [h]
    have e := hy (x i - 1)
    rw [sub_add_cancel] at e
    unfold Edge at *
    omega

variable {L B D : ℤ} (hL : 0 < L) (hB : 4 ≤ B) (hD : 4 ≤ D)
  (eL : L % 2 = 0) (eB : B % 2 = 0) (eD : D % 2 = 0)

def winding (f : Crown L →o Crown B) : ℤ := increment hL f / B

include hB eL in
theorem increment_eq (f : Crown L →o Crown B) :
    increment hL f = B * winding hL f :=
  (Int.mul_ediv_cancel' (increment_dvd hL hB eL f)).symm

include hB hD eL eB in
theorem comp_res (f : Crown L →o Crown B) (g : Crown B →o Crown D) (i : ℤ) :
    (lift (by omega : 0 < B) g (lift hL f i)) % D = values hL (g.comp f) i := by
  rw [lift_res _ hD eB]
  have h : res B (by omega) (lift hL f i) = f (res L hL i) :=
    Crown.ext' (lift_res hL hB eL f i)
  unfold values
  rw [h]
  rfl

include hB hD eL eB eD in
theorem increment_comp (f : Crown L →o Crown B) (g : Crown B →o Crown D) :
    increment hL (g.comp f) = winding hL f * increment (by omega : 0 < B) g := by
  have p : 0 < B := by omega
  let z := fun i => lift p g (lift hL f i)
  have hw : Walk z := walk_comp (lift_walk hL hB eL eB f) (lift_walk p hD eB eD g)
  have hp : Period L (winding hL f * increment p g) z := by
    intro i
    unfold z
    rw [lift_period hL f i, increment_eq hL hB eL f, mul_comm B]
    exact period_mul (lift_period p g) _ _
  have hd := dvd_mul_of_dvd_right (increment_dvd p hD eB g) (winding hL f)
  have eq : project hL (by omega : 0 < D) eL eD hd z hw hp = g.comp f := by
    apply OrderHom.ext
    funext a
    exact Crown.ext' ((comp_res hL hB hD eL eB f g a.val).trans
      (by unfold values; rw [res_self]))
  rw [← eq]
  exact increment_project hL hD eL eD hd hw hp

include hB hD eL eB eD in
theorem winding_comp (f : Crown L →o Crown B) (g : Crown B →o Crown D) :
    winding hL (g.comp f) = winding (by omega : 0 < B) g * winding hL f := by
  apply mul_left_cancel₀ (by omega : D ≠ 0)
  rw [← increment_eq hL hD eL, increment_comp hL hB hD eL eB eD,
    increment_eq _ hD eB g]
  ring

include hB eL eB in
theorem saturated_lift {f : Crown L →o Crown B} {s : ℤ}
    (hs : s = 1 ∨ s = -1) (hf : increment hL f = s * L) (i : ℤ) :
    lift hL f i = values hL f 0 + s * i := by
  obtain ⟨u, _, hu, H⟩ := saturated_formula hL hB eL eB (f := f)
    (by rw [hf]; rcases hs with rfl | rfl <;> simp)
  rw [H, mul_right_cancel₀ hL.ne' (hu.symm.trans hf)]

/- The seed must be reduced in the final target. The sign is the slope,
not the winding, which may have absolute value greater than one. -/
include hB hD eL eB eD in
theorem saturated_comp (f : Crown L →o Crown B) (g : Crown B →o Crown D)
    {s t : ℤ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hf : increment hL f = s * L) (hg : increment (by omega : 0 < B) g = t * B) :
    increment hL (g.comp f) = (t * s) * L ∧
    ∀ i, values hL (g.comp f) i =
      (values (by omega : 0 < B) g 0 + t * values hL f 0 + (t * s) * i) % D := by
  constructor
  · rw [increment_comp hL hB hD eL eB eD, hg, mul_assoc, ← hf, increment_eq hL hB eL f]
    ring
  · intro i
    rw [← comp_res hL hB hD eL eB, saturated_lift _ hD eB eD ht hg,
      saturated_lift hL hB eL eB hs hf]
    congr 1
    ring

end FiniteCircle
