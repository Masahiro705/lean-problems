module
public import TriangleData.Exact
public import TriangleData.Nondegenerate

@[expose] public section
namespace TriangleData.Exact

noncomputable def arccosData (a b c p q r : ℚ) : Data :=
  ⟨a,b,c,Real.arccos p,Real.arccos q,Real.arccos r⟩

theorem check_realizable (a b c p q r : ℚ) :
    check a b c p q r = true ↔ (arccosData a b c p q r).Realizable := by
  rw [check,decide_eq_true_eq,realizable_iff_valid_second]
  constructor
  · rintro ⟨ha,hb,hc,hH,hp,hq,hr⟩
    have pb := cosine_bounds hb hc hH hp
    have qb := cosine_bounds hc ha ((H_cyclic a b c) ▸ hH) hq
    have rb := cosine_bounds ha hb ((H_cyclic b c a) ▸ ((H_cyclic a b c) ▸ hH)) hr
    have pR : -(1:ℝ) < (p:ℝ) ∧ (p:ℝ)<1 := by exact_mod_cast pb
    have qR : -(1:ℝ) < (q:ℝ) ∧ (q:ℝ)<1 := by exact_mod_cast qb
    have rR : -(1:ℝ) < (r:ℝ) ∧ (r:ℝ)<1 := by exact_mod_cast rb
    refine ⟨⟨by change 0 < (a:ℝ); exact_mod_cast ha,by change 0 < (b:ℝ); exact_mod_cast hb,by change 0 < (c:ℝ); exact_mod_cast hc,
      Real.arccos_pos.mpr pR.2,Real.arccos_pos.mpr qR.2,Real.arccos_pos.mpr rR.2,
      Real.arccos_lt_pi.mpr pR.1,Real.arccos_lt_pi.mpr qR.1,Real.arccos_lt_pi.mpr rR.1⟩,?_⟩
    have ep : 2*(b:ℝ)*(c:ℝ)*(p:ℝ) = U (a:ℝ) (b:ℝ) (c:ℝ) := by unfold U at *; exact_mod_cast hp
    have eq : 2*(c:ℝ)*(a:ℝ)*(q:ℝ) = U (b:ℝ) (c:ℝ) (a:ℝ) := by unfold U at *; exact_mod_cast hq
    have er : 2*(a:ℝ)*(b:ℝ)*(r:ℝ) = U (c:ℝ) (a:ℝ) (b:ℝ) := by unfold U at *; exact_mod_cast hr
    simp only [arccosData,Data.Second,Real.cos_arccos pR.1.le pR.2.le,
      Real.cos_arccos qR.1.le qR.2.le,Real.cos_arccos rR.1.le rR.2.le]
    unfold U at ep eq er
    exact ⟨by linarith only [ep],by linarith only [eq],by linarith only [er]⟩
  · rintro ⟨hv,hs⟩
    have ha : 0<a := by exact_mod_cast (show 0 < (a:ℝ) from hv.ha)
    have hb : 0<b := by exact_mod_cast (show 0 < (b:ℝ) from hv.hb)
    have hc : 0<c := by exact_mod_cast (show 0 < (c:ℝ) from hv.hc)
    have pR : -(1:ℝ) < (p:ℝ) ∧ (p:ℝ)<1 := ⟨Real.arccos_lt_pi.mp hv.hAπ,Real.arccos_pos.mp hv.hA⟩
    have qR : -(1:ℝ) < (q:ℝ) ∧ (q:ℝ)<1 := ⟨Real.arccos_lt_pi.mp hv.hBπ,Real.arccos_pos.mp hv.hB⟩
    have rR : -(1:ℝ) < (r:ℝ) ∧ (r:ℝ)<1 := ⟨Real.arccos_lt_pi.mp hv.hCπ,Real.arccos_pos.mp hv.hC⟩
    simp only [arccosData,Data.Second,Real.cos_arccos pR.1.le pR.2.le,
      Real.cos_arccos qR.1.le qR.2.le,Real.cos_arccos rR.1.le rR.2.le] at hs
    have ep : 2*(b:ℝ)*(c:ℝ)*(p:ℝ) = U (a:ℝ) (b:ℝ) (c:ℝ) := by unfold U; linarith only [hs.1]
    have eq : 2*(c:ℝ)*(a:ℝ)*(q:ℝ) = U (b:ℝ) (c:ℝ) (a:ℝ) := by unfold U; linarith only [hs.2.1]
    have er : 2*(a:ℝ)*(b:ℝ)*(r:ℝ) = U (c:ℝ) (a:ℝ) (b:ℝ) := by unfold U; linarith only [hs.2.2]
    have hp : 2*b*c*p=U a b c := by unfold U at *; exact_mod_cast ep
    have hq : 2*c*a*q=U b c a := by unfold U at *; exact_mod_cast eq
    have hr : 2*a*b*r=U c a b := by unfold U at *; exact_mod_cast er
    have pb : -(1:ℚ) < p ∧ p<1 := by exact_mod_cast pR
    have hpos : 0 < (2*b*c)^2*((1-p)*(1+p)) :=
      mul_pos (sq_pos_of_pos (by positivity)) (mul_pos (by linarith only [pb.2]) (by linarith only [pb.1]))
    refine ⟨ha,hb,hc,?_,hp,hq,hr⟩
    unfold H
    rw [← hp]
    nlinarith only [hpos]

/-- The integer-only flag recognizes exactly the existing geometric predicate. -/
theorem checkInt_realizable (a b c p q r : ℚ) :
    checkInt a b c p q r = true ↔ (arccosData a b c p q r).Realizable := by
  rw [checkInt_eq_check, check_realizable]

/-- A successful rational construction also realizes all three checked angles,
not just the lengths used by the coordinate routine. -/
theorem rationalCoords_realizes {a b c p q r x y : ℚ}
    (hcheck : checkInt a b c p q r = true)
    (hcoords : rationalCoords? a b c = some (x,y)) :
    (⟨0, ((c:ℝ):ℂ), ⟨x,y⟩⟩ : Triangle).Realizes (arccosData a b c p q r) := by
  obtain ⟨hv,hs⟩ := (realizable_iff_valid_second _).mp ((checkInt_realizable ..).mp hcheck)
  obtain ⟨ha,hb,hc,hb2,ha2,hy⟩ := rationalCoords_spec hcoords
  have haR : 0 < (a:ℝ) := by exact_mod_cast ha
  have hbR : 0 < (b:ℝ) := by exact_mod_cast hb
  have hcR : 0 < (c:ℝ) := by exact_mod_cast hc
  have hyR : 0 < (y:ℝ) := by exact_mod_cast hy
  have hbR2 : (x:ℝ)^2+(y:ℝ)^2=(b:ℝ)^2 := by exact_mod_cast hb2
  have haR2 : ((c:ℝ)-(x:ℝ))^2+(y:ℝ)^2=(a:ℝ)^2 := by exact_mod_cast ha2
  let t : Triangle := ⟨0,((c:ℝ):ℂ),⟨x,y⟩⟩
  have nd : t.Nondegenerate := by
    simpa [t,Triangle.Nondegenerate] using (mul_pos hcR hyR).ne'
  have ec : dist t.x t.y = (c:ℝ) := by simp [t,abs_of_pos hcR]
  have eb : dist t.z t.x = (b:ℝ) := by
    apply (sq_eq_sq₀ dist_nonneg hbR.le).mp
    simp only [t,dist_eq_norm,sub_zero,Complex.sq_norm,Complex.normSq_apply]; linear_combination hbR2
  have ea : dist t.y t.z = (a:ℝ) := by
    apply (sq_eq_sq₀ dist_nonneg haR.le).mp
    simp only [t,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]; linear_combination haR2
  exact ⟨nd,ea,eb,ec,
    recover_angle _ _ _ ea eb ec hbR hcR hv.hA hv.hAπ hs.1,
    recover_angle _ _ _ eb ec ea hcR haR hv.hB hv.hBπ hs.2.1,
    recover_angle _ _ _ ec ea eb haR hbR hv.hC hv.hCπ hs.2.2⟩

end TriangleData.Exact
