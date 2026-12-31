import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Finiteness of proper classes at fixed nonsquare determinant

We use Gauss's convention `(a,b,c) = a X² + 2 b XY + c Y²`.
A weak reduction suffices. Minimize the absolute value of the first coefficient,
then reduce the middle coefficient modulo the first by a shear. Rotating the
axes proves that the absolute value of the last coefficient is at least that
of the first. This works simultaneously for both signs of the determinant.
-/

namespace GaussSecond

private structure Form where
  a : ℤ
  b : ℤ
  c : ℤ

private def Form.disc (f : Form) : ℤ := f.b ^ 2 - f.a * f.c

private def Form.act (f : Form) (r s t u : ℤ) : Form :=
  ⟨f.a*r^2 + 2*f.b*r*t + f.c*t^2,
   f.a*r*s + f.b*(r*u+s*t) + f.c*t*u,
   f.a*s^2 + 2*f.b*s*u + f.c*u^2⟩

private def Form.Proper (f g : Form) : Prop :=
  ∃ r s t u : ℤ, r*u - s*t = 1 ∧ f.act r s t u = g

private theorem Form.act_mul (f : Form) (r s t u w x y z : ℤ) :
    (f.act r s t u).act w x y z =
      f.act (r*w+s*y) (r*x+s*z) (t*w+u*y) (t*x+u*z) := by
  unfold act
  congr 1 <;> ring

private theorem Form.act_id (f : Form) : f.act 1 0 0 1 = f := by
  simp [act]

private theorem Form.Proper.refl (f : Form) : f.Proper f :=
  ⟨1, 0, 0, 1, by decide, f.act_id⟩

private theorem Form.Proper.trans {f g k : Form} (h : f.Proper g) (h' : g.Proper k) :
    f.Proper k := by
  obtain ⟨r,s,t,u, hd,rfl⟩ := h
  obtain ⟨w,x,y,z, hd',rfl⟩ := h'
  refine ⟨r*w+s*y,r*x+s*z,t*w+u*y,t*x+u*z, ?_, (f.act_mul r s t u w x y z).symm⟩
  calc
    _ = (r*u - s*t)*(w*z - x*y) := by ring
    _ = 1 := by rw [hd, hd', mul_one]

private theorem Form.Proper.symm {f g : Form} (h : f.Proper g) : g.Proper f := by
  obtain ⟨r,s,t,u, hd,rfl⟩ := h
  refine ⟨u,-s,-t,r,by linarith,?_⟩
  rw [Form.act_mul, show r*u + s*(-t) = 1 by linarith,
    show r*(-s)+s*r = 0 by ring, show t*u+u*(-t) = 0 by ring,
    show t*(-s)+u*r = 1 by linarith, Form.act_id]

private theorem Form.Proper.disc_eq {f g : Form} (h : f.Proper g) : g.disc = f.disc := by
  obtain ⟨r,s,t,u, hd,rfl⟩ := h
  calc
    _ = f.disc * (r*u-s*t)^2 := by unfold Form.disc Form.act; ring
    _ = f.disc := by rw [hd, one_pow, mul_one]

private theorem Form.ne_zero {f : Form} {D : ℤ} (hn : ∀ z : ℤ, z ^ 2 ≠ D)
    (hd : f.disc = D) : f.a ≠ 0 := by
  intro h
  apply hn f.b
  simpa [disc, h] using hd

private theorem Form.size {f : Form} {D : ℤ} (hd : f.disc = D) :
    f.a.natAbs * f.c.natAbs ≤ f.b.natAbs ^ 2 + D.natAbs := by
  rw [← Int.natAbs_mul, ← Int.natAbs_pow]
  rw [show f.a * f.c = f.b ^ 2 - D by unfold disc at hd; omega]
  exact Int.natAbs_sub_le _ _

private theorem Form.bound {f : Form} {D : ℤ} (hd : f.disc = D)
    (hb : f.b.natAbs < f.a.natAbs) (hc : f.a.natAbs ≤ f.c.natAbs) :
    f.a.natAbs ≤ D.natAbs := by
  have hprod := size hd
  have h₁ := Nat.mul_le_mul_left f.a.natAbs hc
  have h₂ := Nat.mul_le_mul_left f.a.natAbs (show f.b.natAbs + 1 ≤ f.a.natAbs from hb)
  have h₃ := Nat.mul_le_mul_right f.b.natAbs hb.le
  rw [Nat.mul_add, Nat.mul_one] at h₂
  rw [sq] at hprod
  omega

private theorem Form.reduce (f : Form) (D : ℤ) (hn : ∀ z : ℤ, z ^ 2 ≠ D) (hd : f.disc = D) :
    ∃ g : Form, f.Proper g ∧ g.b.natAbs < g.a.natAbs ∧ g.a.natAbs ≤ g.c.natAbs := by
  obtain ⟨g, hg, hmin⟩ := (measure (fun g : Form => g.a.natAbs)).wf.has_min
    {g | f.Proper g} ⟨f, Form.Proper.refl f⟩
  change f.Proper g at hg
  have ha := ne_zero hn (hg.disc_eq.trans hd)
  let k := g.act 1 (-(g.b/g.a)) 0 1
  have hfg : f.Proper k := hg.trans ⟨1, -(g.b/g.a), 0, 1, by simp, rfl⟩
  have hka : k.a = g.a := by simp [k, act]
  have hkb : k.b = g.b % g.a := by
    simp only [k, act, mul_one, mul_zero, add_zero, mul_neg]
    have h := Int.emod_add_mul_ediv g.b g.a
    omega
  have hb : k.b.natAbs < k.a.natAbs := by
    rw [hkb, hka]
    have := Int.emod_lt g.b ha
    have := Int.emod_nonneg g.b ha
    omega
  have hc : k.a.natAbs ≤ k.c.natAbs := by
    have hswap := hmin (k.act 0 (-1) 1 0) (hfg.trans ⟨0,-1,1,0,by decide,rfl⟩)
    change ¬ (k.act 0 (-1) 1 0).a.natAbs < g.a.natAbs at hswap
    rw [hka]
    simpa [act] using not_lt.mp hswap
  exact ⟨k, hfg, hb, hc⟩

private def encode (N : ℕ) (x : ℤ) (h : x.natAbs ≤ N) : Fin (2*N+1) :=
  ⟨(x + (N : ℤ)).toNat, by omega⟩

private theorem encode_inj {N : ℕ} {x y : ℤ} {hx : x.natAbs ≤ N} {hy : y.natAbs ≤ N}
    (h : encode N x hx = encode N y hy) : x = y := by
  have := congrArg Fin.val h
  simp only [encode] at this
  omega

private theorem Form.same {f g : Form} {D : ℤ} (hn : ∀ z : ℤ, z ^ 2 ≠ D)
    (hf : f.disc = D) (hg : g.disc = D) (ha : f.a = g.a) (hb : f.b = g.b) : f = g := by
  have hc : f.c = g.c := by
    apply mul_left_cancel₀ (ne_zero hn hf)
    unfold disc at hf hg
    rw [← ha, ← hb] at hg
    omega
  cases f
  cases g
  simp_all only

/-- Any sequence of integral forms of a fixed nonsquare determinant contains
two properly equivalent forms. The change of variables is given explicitly
in the direction from the earlier form to the later form. -/
theorem reduction_pigeonhole (D : ℤ) (hD : ∀ z : ℤ, z ^ 2 ≠ D)
    (a b c : ℕ → ℤ) (det : ∀ n, b n ^ 2 - a n * c n = D) :
    ∃ i j : ℕ, i < j ∧ ∃ r s t u : ℤ, r*u - s*t = 1 ∧
      a i*r^2 + 2*b i*r*t + c i*t^2 = a j ∧
      a i*r*s + b i*(r*u+s*t) + c i*t*u = b j ∧
      a i*s^2 + 2*b i*s*u + c i*u^2 = c j := by
  let f (n : ℕ) : Form := ⟨a n, b n, c n⟩
  choose g hg hba hac using fun n => (f n).reduce D hD (det n)
  have hdisc (n : ℕ) : (g n).disc = D := (hg n).disc_eq.trans (det n)
  have ha (n : ℕ) := Form.bound (hdisc n) (hba n) (hac n)
  have hb (n : ℕ) := (hba n).le.trans (ha n)
  let key (n : ℕ) := (encode D.natAbs (g n).a (ha n), encode D.natAbs (g n).b (hb n))
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite key
  have eq := Form.same hD (hdisc i) (hdisc j)
    (encode_inj (hx := ha i) (hy := ha j) (congrArg Prod.fst he))
    (encode_inj (hx := hb i) (hy := hb j) (congrArg Prod.snd he))
  have hfg := hg i
  rw [eq] at hfg
  have hp := hfg.trans (hg j).symm
  suffices hh : ∃ i j : ℕ, i < j ∧ (f i).Proper (f j) by
    obtain ⟨k,l,hkl,r,s,t,u,hd,hm⟩ := hh
    exact ⟨k,l,hkl,r,s,t,u,hd,congrArg Form.a hm,congrArg Form.b hm,congrArg Form.c hm⟩
  rcases hij.lt_or_gt with lt | gt
  · exact ⟨i,j,lt,hp⟩
  · exact ⟨j,i,gt,hp.symm⟩

/-- For the three small determinants in §262 every form is properly
equivalent to the principal form or its negative. Here we record the
consequence for the leading coefficient, without assuming primitivity. -/
theorem small_rep {a b c D : ℤ} (hd : b^2 - a*c = D) (hD : D = -1 ∨ D = 2 ∨ D = -2) :
    ∃ x y : ℤ, a = x^2 - D*y^2 ∨ a = -(x^2 - D*y^2) := by
  have hn : ∀ z : ℤ, z ^ 2 ≠ D := by
    intro z hz
    have hz' : z ≤ -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ 2 ≤ z := by omega
    rcases hz' with h | h | h | h | h
    · nlinarith [show D ≤ 2 by omega]
    · rw [h] at hz; norm_num at hz; omega
    · rw [h] at hz; norm_num at hz; omega
    · rw [h] at hz; norm_num at hz; omega
    · nlinarith [show D ≤ 2 by omega]
  let f : Form := ⟨a,b,c⟩
  obtain ⟨g, hg, hb, hc⟩ := f.reduce D hn hd
  have hdet := hg.disc_eq.trans hd
  have hab := Form.bound hdet hb hc
  have hd₂ : D.natAbs ≤ 2 := by omega
  have ha : g.a.natAbs = 1 := by
    by_contra h
    have he : g.a.natAbs = 2 := by omega
    have hsize := Form.size hdet
    have hb₂ : g.b.natAbs = 0 ∨ g.b.natAbs = 1 := by omega
    rcases hb₂ with h₀ | h₀ <;> rw [he, h₀] at hsize <;> omega
  have hz : g.b = 0 := by omega
  obtain ⟨x,s,y,u,_,he⟩ := hg.symm
  have hx := congrArg Form.a he
  change g.a*x^2 + 2*g.b*x*y + g.c*y^2 = a at hx
  unfold Form.disc at hdet
  refine ⟨x,y,?_⟩
  rcases show g.a = 1 ∨ g.a = -1 by omega with h | h
  · left
    rw [← hx, ← hdet, h, hz]
    ring
  · right
    rw [← hx, ← hdet, h, hz]
    ring

end GaussSecond
