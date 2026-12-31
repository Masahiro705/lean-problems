import GaussSecond.Classical.Base
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.Ideal.Operations

/-!
# Oriented lattices in ℤ[√D]

The integer component records the signed determinant of the ordered basis.
Scaling an ideal by α multiplies this component by N(α). This keeps track
of the orientation also when the norm is negative.
-/
namespace GaussSecond.ClassicalProof

abbrev Oriented (D : ℤ) := ℤ × Ideal (Zsqrtd D)

variable {D : ℤ}

def scale (x : Zsqrtd D) : Oriented D := (x.norm, Ideal.span {x})

theorem scale_one : scale (1 : Zsqrtd D) = 1 := by
  apply Prod.ext
  · exact Zsqrtd.norm_one
  · exact Ideal.span_singleton_one.trans Ideal.one_eq_top.symm

theorem scale_mul (x y : Zsqrtd D) : scale (x*y) = scale x * scale y :=
  Prod.ext (Zsqrtd.norm_mul x y) (Ideal.span_singleton_mul_span_singleton x y).symm

def Similar (A B : Oriented D) : Prop :=
  ∃ x y : Zsqrtd D, x.norm ≠ 0 ∧ y.norm ≠ 0 ∧ scale x * A = scale y * B

namespace Similar
variable {A B C E : Oriented D}

@[refl] theorem refl (A : Oriented D) : Similar A A :=
  ⟨1,1,by simp,by simp,rfl⟩

@[symm] theorem symm (h : Similar A B) : Similar B A := by
  obtain ⟨x,y,hx,hy,e⟩ := h
  exact ⟨y,x,hy,hx,e.symm⟩

theorem trans (h : Similar A B) (k : Similar B C) : Similar A C := by
  obtain ⟨x,y,hx,hy,e⟩ := h
  obtain ⟨z,w,hz,hw,f⟩ := k
  refine ⟨z*x,y*w,by rw [Zsqrtd.norm_mul]; exact mul_ne_zero hz hx,
    by rw [Zsqrtd.norm_mul]; exact mul_ne_zero hy hw,?_⟩
  rw [scale_mul, scale_mul, mul_assoc, e, mul_left_comm, f, mul_assoc]

theorem mul (h : Similar A B) (k : Similar C E) : Similar (A*C) (B*E) := by
  obtain ⟨x,y,hx,hy,e⟩ := h
  obtain ⟨z,w,hz,hw,f⟩ := k
  refine ⟨x*z,y*w,by rw [Zsqrtd.norm_mul]; exact mul_ne_zero hx hz,
    by rw [Zsqrtd.norm_mul]; exact mul_ne_zero hy hw,?_⟩
  rw [scale_mul, scale_mul, mul_mul_mul_comm, e, f, mul_mul_mul_comm]

end Similar

namespace Form
def vec (D : ℤ) (f : Form) (x y : ℤ) : Zsqrtd D := ⟨f.a*x+f.b*y,y⟩
def lat (D : ℤ) (f : Form) : Oriented D :=
  (f.a, Ideal.span {(f.a : Zsqrtd D), (⟨f.b,1⟩ : Zsqrtd D)})

theorem vec_mem (D : ℤ) (f : Form) (x y : ℤ) : f.vec D x y ∈ (f.lat D).2 := by
  refine Ideal.mem_span_pair.mpr ⟨x,y,?_⟩
  ext <;> simp [vec]
  ring

theorem mem_vec {f : Form} (h : f.disc = D) {z : Zsqrtd D} (hz : z ∈ (f.lat D).2) :
    ∃ x y : ℤ, z = f.vec D x y := by
  obtain ⟨u,v,rfl⟩ := Ideal.mem_span_pair.mp hz
  refine ⟨u.re-f.b*u.im-f.c*v.im, u.im*f.a+v.re+v.im*f.b, ?_⟩

  ext <;> simp [vec, ← h, disc] <;> ring

theorem norm_vec {f : Form} (h : f.disc = D) (r t : ℤ) :
    (f.vec D r t).norm = f.a * evalForm f.a f.b f.c r t := by
  subst D; simp only [Zsqrtd.norm_def,vec,disc,evalForm]; ring

/-- A basis substitution is the same as scalar multiplication of both
columns in the quadratic order, after clearing a denominator. -/
private theorem substitute {f : Form} (h : f.disc = D) {m : M} (hm : m.det = 1)
    (x y : ℤ) :
    f.vec D m.r m.t * (f.act m).vec D x y =
    ((f.act m).a : Zsqrtd D) * f.vec D (m.r*x+m.s*y) (m.t*x+m.u*y) := by

  unfold M.det at hm
  ext <;> simp only [vec,act,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,← h,disc]
  · linear_combination -(f.b^2-f.a*f.c)*m.t*y*hm
  · linear_combination -(f.a*m.r+f.b*m.t)*y*hm

theorem Proper.similar {f g : Form} (h : f.Proper g) (hd : f.disc = D)
    (hn : ∀ z : ℤ, z^2 ≠ D) : Similar (f.lat D) (g.lat D) := by
  have hga := g.a_ne (by rw [h.disc_eq,hd]; exact hn)
  have hfa := f.a_ne (by rw [hd]; exact hn)
  obtain ⟨m,hm,rfl⟩ := h
  have he : (f.vec D m.r m.t).norm = f.a*(f.act m).a := norm_vec hd _ _
  refine ⟨(f.act m).a, f.vec D m.r m.t, by rw [Zsqrtd.norm_intCast]; exact mul_ne_zero hga hga,
    by rw [he]; exact mul_ne_zero hfa hga, Prod.ext ?_ ?_⟩
  · change (↑(f.act m).a : Zsqrtd D).norm*f.a = (f.vec D m.r m.t).norm*(f.act m).a
    rw [he,Zsqrtd.norm_intCast]; ring
  change Ideal.span {((f.act m).a : Zsqrtd D)} * (f.lat D).2 =
    Ideal.span {f.vec D m.r m.t} * ((f.act m).lat D).2
  apply le_antisymm <;> apply Ideal.span_singleton_mul_le_iff.mpr
  · intro z hz
    obtain ⟨x,y,rfl⟩ := mem_vec hd hz
    refine Ideal.mem_span_singleton_mul.mpr ⟨_,vec_mem D (f.act m)
      (m.u*x-m.s*y) (m.r*y-m.t*x), ?_⟩
    rw [substitute hd hm]
    unfold M.det at hm
    rw [show m.r*(m.u*x-m.s*y)+m.s*(m.r*y-m.t*x) = x by linear_combination x*hm,
        show m.t*(m.u*x-m.s*y)+m.u*(m.r*y-m.t*x) = y by linear_combination y*hm]
  · intro z hz
    have hd' : (f.act m).disc = D := by simp [disc_act,hm,hd]
    obtain ⟨x,y,rfl⟩ := mem_vec hd' hz
    exact Ideal.mem_span_singleton_mul.mpr ⟨_,vec_mem D f _ _,(substitute hd hm x y).symm⟩


private def wedge (x y : Zsqrtd D) := x.re*y.im-x.im*y.re

private theorem wedge_vec (x : Zsqrtd D) (f : Form) (r s t u : ℤ) :
    wedge (x*f.vec D r t) (x*f.vec D s u) = x.norm*f.a*(r*u-s*t) := by
  simp only [wedge,vec,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.norm_def]
  ring

private theorem get_column {f g : Form} (hf : f.disc = D) {x y : Zsqrtd D}
    (h : Ideal.span {x} * (f.lat D).2 = Ideal.span {y} * (g.lat D).2) (i j : ℤ) :
    ∃ r t : ℤ, x * f.vec D r t = y * g.vec D i j := by
  have hz : y * g.vec D i j ∈ Ideal.span {x} * (f.lat D).2 := by
    rw [h]; exact Ideal.mem_span_singleton_mul.mpr ⟨_,vec_mem D g i j,rfl⟩
  obtain ⟨z,hz,he⟩ := Ideal.mem_span_singleton_mul.mp hz
  obtain ⟨r,t,rfl⟩ := mem_vec hf hz
  exact ⟨r,t,he⟩

/-- The signed determinant rules out an improper change of basis. -/
theorem proper_of_similar {f g : Form} (hf : f.disc = D) (hg : g.disc = D)
    (hn : ∀ z : ℤ, z^2 ≠ D) (h : Similar (f.lat D) (g.lat D)) : f.Proper g := by
  obtain ⟨x,y,hx,_,hs⟩ := h
  have ha : x.norm*f.a = y.norm*g.a := congrArg Prod.fst hs
  have hi : Ideal.span {x} * (f.lat D).2 = Ideal.span {y} * (g.lat D).2 := congrArg Prod.snd hs
  have hne := mul_ne_zero hx (f.a_ne (by rw [hf]; exact hn))
  obtain ⟨r,t,h1⟩ := get_column hf hi 1 0
  obtain ⟨s,u,h2⟩ := get_column hf hi 0 1
  have det : r*u-s*t = 1 := by
    apply mul_left_cancel₀ hne
    rw [← wedge_vec,h1,h2,wedge_vec,ha]; ring
  have H (i j v w : ℤ) (e : x*f.vec D v w = y*g.vec D i j) :
      evalForm f.a f.b f.c v w = evalForm g.a g.b g.c i j := by
    apply mul_left_cancel₀ hne
    rw [mul_assoc, ← norm_vec hf, ← Zsqrtd.norm_mul,e,Zsqrtd.norm_mul,norm_vec hg,
      ← mul_assoc,← ha]
  have ha' := H _ _ _ _ h1
  have hc' := H _ _ _ _ h2
  have hadd (a b c d : ℤ) (F : Form) : F.vec D a b + F.vec D c d = F.vec D (a+c) (b+d) := by
    ext <;> simp [vec]
    ring
  have hb' := H (1+0) (0+1) (r+s) (t+u) (by
    rw [← hadd, ← hadd, mul_add, mul_add, h1, h2])
  refine ⟨⟨r,s,t,u⟩,det,?_⟩
  unfold evalForm at ha' hb' hc'
  apply Form.ext <;> simp only [act] <;> linarith

end Form
end GaussSecond.ClassicalProof
