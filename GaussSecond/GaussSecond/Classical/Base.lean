import GaussSecond.Character
import GaussSecond.Reduction

/-! Proper substitution of forms, with Gauss's middle coefficient convention. -/
namespace GaussSecond.ClassicalProof

@[ext] structure M where
  r : ℤ
  s : ℤ
  t : ℤ
  u : ℤ
deriving DecidableEq

namespace M

instance : One M := ⟨⟨1,0,0,1⟩⟩
instance : Mul M := ⟨fun x y => ⟨x.r*y.r+x.s*y.t, x.r*y.s+x.s*y.u,
    x.t*y.r+x.u*y.t, x.t*y.s+x.u*y.u⟩⟩
theorem mul_def (x y : M) : x*y = ⟨x.r*y.r+x.s*y.t, x.r*y.s+x.s*y.u,
    x.t*y.r+x.u*y.t, x.t*y.s+x.u*y.u⟩ := rfl
theorem one_def : (1 : M) = ⟨1,0,0,1⟩ := rfl

instance : Monoid M where
  mul_assoc a b c := by simp only [mul_def]; congr 1 <;> ring
  one_mul a := by simp [mul_def, one_def]
  mul_one a := by simp [mul_def, one_def]

def det (x : M) := x.r*x.u-x.s*x.t
def adj (x : M) : M := ⟨x.u,-x.s,-x.t,x.r⟩
@[simp] theorem det_one : (1 : M).det = 1 := by decide
@[simp] theorem det_mul (x y : M) : (x*y).det = x.det*y.det := by
  simp only [mul_def,det]; ring
@[simp] theorem det_adj (x : M) : x.adj.det = x.det := by
  simp only [adj,det]; ring
theorem mul_adj {x : M} (h : x.det = 1) : x*x.adj = 1 := by
  unfold det at h
  simp only [mul_def,one_def,adj]; congr 1 <;> linarith
theorem adj_mul {x : M} (h : x.det = 1) : x.adj*x = 1 := by
  unfold det at h
  simp only [mul_def,one_def,adj]; congr 1 <;> linarith
end M

@[ext] structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
deriving DecidableEq

namespace Form

def disc (f : Form) := f.b^2 - f.a*f.c
def prim (f : Form) := ∃ i j k : ℤ, f.a*i+2*f.b*j+f.c*k=1
def act (f : Form) (m : M) : Form :=
  ⟨f.a*m.r^2 + 2*f.b*m.r*m.t + f.c*m.t^2,
   f.a*m.r*m.s + f.b*(m.r*m.u+m.s*m.t) + f.c*m.t*m.u,
   f.a*m.s^2 + 2*f.b*m.s*m.u + f.c*m.u^2⟩

theorem act_mul (f : Form) (m n : M) : f.act (m*n) = (f.act m).act n := by
  simp only [act,M.mul_def]; congr 1 <;> ring
@[simp] theorem act_one (f : Form) : f.act 1 = f := by simp [act,M.one_def]
theorem disc_act (f : Form) (m : M) : (f.act m).disc = f.disc*m.det^2 := by
  unfold act disc M.det; ring
theorem a_ne (f : Form) (hn : ∀ z : ℤ, z^2 ≠ f.disc) : f.a ≠ 0 := by
  intro h
  exact hn f.b (by simp [disc,h])

def Proper (f g : Form) := ∃ m : M, m.det = 1 ∧ f.act m = g
@[refl] theorem Proper.refl (f : Form) : f.Proper f := ⟨1,M.det_one,f.act_one⟩
theorem Proper.trans {f g k : Form} (h : f.Proper g) (h' : g.Proper k) : f.Proper k := by
  obtain ⟨m,hm,rfl⟩ := h
  obtain ⟨n,hn,rfl⟩ := h'
  exact ⟨m*n,by simp [hm,hn],act_mul ..⟩
@[symm] theorem Proper.symm {f g : Form} (h : f.Proper g) : g.Proper f := by
  obtain ⟨m,hm,rfl⟩ := h
  exact ⟨m.adj, by simpa using hm, by rw [← act_mul, M.mul_adj hm,act_one]⟩
theorem Proper.disc_eq {f g : Form} (h : f.Proper g) : g.disc = f.disc := by
  obtain ⟨m,hm,rfl⟩ := h
  simp [disc_act,hm]

end Form
end GaussSecond.ClassicalProof
