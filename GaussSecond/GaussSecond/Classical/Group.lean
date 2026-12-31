import GaussSecond.Classical.Classes
import GaussSecond.Classical.Products

/-!
# Gauss composition on the proper classes

The group elements are proper classes of properly primitive forms. A product
is constructed by concordant representatives. Its oriented ideal determines
its proper class uniquely, so every choice in the construction disappears.
-/
noncomputable section
namespace GaussSecond.ClassicalProof
variable {D : ℤ}

def reprForm (x : Classes D) : Primitive D := (cls_surj D x).choose
@[simp] theorem cls_repr (x : Classes D) : cls (reprForm x) = x :=
  (cls_surj D x).choose_spec

private def latOf (x : Classes D) := (reprForm x).f.lat D

instance : One (Classes D) := ⟨cls (principal D)⟩
instance : Inv (Classes D) := ⟨fun x => cls (conjugate (reprForm x))⟩

variable [hD : Fact (∀ z : ℤ, z^2 ≠ D)]

private theorem lat_cls (F : Primitive D) : Similar (latOf (cls F)) (F.f.lat D) :=
  (cls_eq.mp (cls_repr (cls F))).similar (reprForm (cls F)).disc hD.out

private theorem lat_inj {x y : Classes D} (h : Similar (latOf x) (latOf y)) : x = y := by
  have he : cls (reprForm x) = cls (reprForm y) :=
    cls_eq.mpr (Form.proper_of_similar (reprForm x).disc (reprForm y).disc hD.out h)
  simpa using he

private theorem product_exists (x y : Classes D) :
    ∃ z : Classes D, Similar (latOf z) (latOf x * latOf y) := by
  obtain ⟨a,b,A,k,hf,hg,hc,_,H,e⟩ := concordant hD.out (reprForm x) (reprForm y)
  have hd : b^2-a*A*k=D := by
    have := H.disc
    rw [e] at this
    exact this
  refine ⟨cls H,(lat_cls H).trans ?_⟩
  rw [e, ← concordant_lat D a b A k hd hc]
  exact ((hf.similar (reprForm x).disc hD.out).mul (hg.similar (reprForm y).disc hD.out)).symm

instance : Mul (Classes D) := ⟨fun x y => (product_exists x y).choose⟩

private theorem lat_mul (x y : Classes D) :
    Similar (latOf (x*y)) (latOf x * latOf y) := (product_exists x y).choose_spec

private theorem lat_one : Similar (latOf (1 : Classes D)) 1 := by
  have h := lat_cls (principal D)
  change Similar (latOf (1 : Classes D)) ((Form.mk 1 0 (-D)).lat D) at h
  rwa [principal_lat] at h

private theorem conj_product (F : Primitive D) : cls (conjugate F) * cls F = 1 := by
  apply lat_inj
  refine (lat_mul _ _).trans (((lat_cls _).mul (lat_cls _)).trans (Similar.trans ?_ lat_one.symm))
  rw [mul_comm]
  change Similar (F.f.lat D * (Form.mk F.f.a (-F.f.b) F.f.c).lat D) 1
  rw [inverse_lat D F.f F.disc F.prim]
  have h := F.f.a_ne (by rw [F.disc]; exact hD.out)
  exact ⟨1,F.f.a,by simp,by rw [Zsqrtd.norm_intCast]; exact mul_ne_zero h h,
    by rw [scale_one,one_mul,mul_one]⟩

instance : CommGroup (Classes D) where
  mul_assoc x y z := by
    apply lat_inj
    have hl := (lat_mul (x*y) z).trans ((lat_mul x y).mul (Similar.refl _))
    have hr := (lat_mul x (y*z)).trans ((Similar.refl _).mul (lat_mul y z))
    rw [mul_assoc] at hl
    exact hl.trans hr.symm
  mul_comm x y := by
    apply lat_inj
    have h := lat_mul x y
    rw [mul_comm (latOf x)] at h
    exact h.trans (lat_mul y x).symm
  mul_one x := by
    apply lat_inj
    have h := (lat_mul x 1).trans ((Similar.refl _).mul lat_one)
    rwa [mul_one] at h
  one_mul x := by
    apply lat_inj
    have h := (lat_mul 1 x).trans (lat_one.mul (Similar.refl _))
    rwa [one_mul] at h
  inv_mul_cancel x := by
    have h := conj_product (reprForm x)
    rw [cls_repr] at h
    exact h

theorem cls_conjugate (F : Primitive D) : cls (conjugate F) = (cls F)⁻¹ :=
  eq_inv_of_mul_eq_one_left (conj_product F)

theorem cls_principal (D : ℤ) : cls (principal D) = 1 := rfl

/-- Gauss's rule, including independence of both substitutions. -/
theorem cls_mul (F G H : Primitive D) {a b A k : ℤ}
    (hf : F.f.Proper ⟨a,b,A*k⟩) (hg : G.f.Proper ⟨A,b,a*k⟩)
    (hc : IsCoprime a A) (he : H.f = ⟨a*A,b,k⟩) :
    cls F * cls G = cls H := by
  apply lat_inj
  have hd := H.disc
  rw [he] at hd
  refine (lat_mul _ _).trans (((lat_cls F).mul (lat_cls G)).trans ?_)
  refine ((hf.similar F.disc hD.out).mul (hg.similar G.disc hD.out)).trans ?_
  rw [concordant_lat D a b A k hd hc,← he]
  exact (lat_cls H).symm

theorem two_torsion_iff (F : Primitive D) :
    cls F ^ 2 = 1 ↔ ∃ R : M, R.det = -1 ∧ F.f.act R = F.f := by
  rw [← ambiguous_iff, cls_conjugate, eq_inv_iff_mul_eq_one, sq]

end GaussSecond.ClassicalProof
