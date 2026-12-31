import GaussSecond.Classical.Base
import GaussSecond.Classical.Represent

/-!
# Properly primitive forms and concordant representatives

Every proper class has representatives whose leading coefficient avoids a
prescribed nonzero integer. This lets us align the middle coefficients of
two forms and read off the coefficients of their composition.
-/

namespace GaussSecond.ClassicalProof

/-- For negative determinant only the positive definite forms are used. -/
structure Primitive (D : ℤ) where
  f : Form
  disc : f.disc = D
  prim : f.prim
  pos : D < 0 → 0 < f.a

theorem Form.Proper.prim {f g : Form} (h : f.Proper g) (hp : f.prim) : g.prim := by
  obtain ⟨m,_,rfl⟩ := h.symm
  obtain ⟨i,j,k,hijk⟩ := hp
  refine ⟨m.r^2*i + 2*m.r*m.s*j + m.s^2*k,
          m.r*m.t*i + (m.r*m.u+m.s*m.t)*j + m.s*m.u*k,
          m.t^2*i + 2*m.t*m.u*j + m.u^2*k, ?_⟩
  simp only [Form.act] at hijk
  linear_combination hijk

theorem Primitive.move {D : ℤ} (F : Primitive D) (g : Form) (h : F.f.Proper g) :
    ∃ G : Primitive D, G.f = g := by
  have hd := h.disc_eq.trans F.disc
  refine ⟨⟨g,hd,h.prim F.prim,?_⟩,rfl⟩
  intro hD
  have hne : g.a ≠ 0 := g.a_ne (by
    intro z
    rw [hd]
    exact ne_of_gt (lt_of_lt_of_le hD (sq_nonneg z)))
  obtain ⟨m,_,rfl⟩ := h
  have he : F.f.a * (F.f.act m).a =
      (F.f.a*m.r+F.f.b*m.t)^2 - D*m.t^2 := by
    have hf := F.disc
    simp only [Form.disc] at hf
    simp only [Form.act]
    linear_combination -m.t^2*hf
  have hh := sub_nonneg.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg hD.le (sq_nonneg m.t))
    (sq_nonneg (F.f.a*m.r+F.f.b*m.t)))
  rw [← he] at hh
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right hh (F.pos hD)) (Ne.symm hne)

theorem Primitive.avoid {D : ℤ} (F : Primitive D) {L : ℤ} (hL : L ≠ 0) :
    ∃ G : Primitive D, F.f.Proper G.f ∧ IsCoprime G.f.a L := by
  obtain ⟨r,s,t,u,hd,hc⟩ := GaussSecond.ClassicalProof.avoid F.prim hL
  let m : M := ⟨r,s,t,u⟩
  have h : F.f.Proper (F.f.act m) := ⟨m,hd,rfl⟩
  obtain ⟨G,hg⟩ := F.move _ h
  refine ⟨G,?_⟩
  rw [hg]
  exact ⟨h,hc⟩

private theorem shear (f : Form) (s : ℤ) :
    f.Proper ⟨f.a,f.b+f.a*s,f.a*s^2+2*f.b*s+f.c⟩ := by
  refine ⟨⟨1,s,0,1⟩,by simp [M.det],?_⟩
  simp [Form.act,add_comm]

private theorem align {f g : Form} (h : IsCoprime f.a g.a) :
    ∃ b c C : ℤ, f.Proper ⟨f.a,b,c⟩ ∧ g.Proper ⟨g.a,b,C⟩ := by
  obtain ⟨i,j,hij⟩ := h
  have eq : g.b + g.a*(j*(f.b-g.b)) = f.b + f.a*(i*(g.b-f.b)) := by
    linear_combination (f.b-g.b)*hij
  have hg := shear g (j*(f.b-g.b))
  rw [eq] at hg
  exact ⟨_,_,_,shear f (i*(g.b-f.b)),hg⟩

/-- Obtain two concordant representatives and the properly primitive form
of determinant D supplied by Gauss's composition formula. -/
theorem concordant {D : ℤ} (hn : ∀ z : ℤ, z^2 ≠ D) (F G : Primitive D) :
    ∃ a b A k : ℤ, F.f.Proper ⟨a,b,A*k⟩ ∧ G.f.Proper ⟨A,b,a*k⟩ ∧
      IsCoprime a A ∧ IsCoprime (a*A) (2*D) ∧ ∃ H : Primitive D, H.f=⟨a*A,b,k⟩ := by
  have hD : D ≠ 0 := by simpa [ne_comm] using hn 0
  have hd : 2*D ≠ 0 := mul_ne_zero (by decide) hD
  obtain ⟨U,hu,huD⟩ := F.avoid hd
  have hua := U.f.a_ne (by rw [U.disc]; exact hn)
  obtain ⟨V,hv,hvD⟩ := G.avoid (mul_ne_zero hua hd)
  have huv := hvD.of_mul_right_left.symm
  have hprod := huD.mul_left hvD.of_mul_right_right
  obtain ⟨b,c,C,hf,hg⟩ := align huv
  have h1 : b^2-U.f.a*c = D := hf.disc_eq.trans U.disc
  have h2 : b^2-V.f.a*C = D := hg.disc_eq.trans V.disc
  have e : V.f.a*C = U.f.a*c := by omega
  obtain ⟨k,rfl⟩ := huv.dvd_of_dvd_mul_left (e.symm ▸ dvd_mul_right U.f.a c)
  have hc : c = V.f.a*k := by
    apply mul_left_cancel₀ hua
    rw [← e]
    ring
  rw [hc] at hf
  have hh : b^2-U.f.a*V.f.a*k = D := by rw [hc, ← mul_assoc] at h1; exact h1
  refine ⟨U.f.a,b,V.f.a,k,hu.trans hf,hv.trans hg,huv,hprod,
    ⟨⟨U.f.a*V.f.a,b,k⟩,hh,?_,fun h => mul_pos (U.pos h) (V.pos h)⟩,rfl⟩
  obtain ⟨u,v,h⟩ := hprod
  refine ⟨u-2*v*k,v*b,0,?_⟩
  dsimp
  linear_combination h + 2*v*hh

end GaussSecond.ClassicalProof
