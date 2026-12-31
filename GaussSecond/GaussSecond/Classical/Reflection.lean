import GaussSecond.Classical.Base

/-!
# Marked improper automorphisms (arts. 163–164, 257–258)

A mark records a particular determinant −1 automorphism of the form.
A primitive fixed vector determines the first basis vector up to sign.
Changing the oriented completion changes the upper-right entry of the
reflection by an even integer. After normalizing that entry, the only
remaining change between marked normal forms is simultaneous negation.
-/

namespace GaussSecond.ClassicalProof

def mirror (m : ℤ) : M := ⟨1,m,0,-1⟩

/-- The first two coefficients together with det R = −1 force trace zero. -/
private lemma trace_zero (f : Form) (hn : ∀ z : ℤ, z^2 ≠ f.disc) (R : M)
    (hd : R.det = -1) (he : f.act R = f) : R.r + R.u = 0 := by
  have ha := f.a_ne hn
  have h₁ := congrArg Form.a he
  have h₂ := congrArg Form.b he
  simp only [Form.act] at h₁ h₂
  unfold M.det at hd
  apply mul_left_cancel₀ ha
  rw [mul_zero]
  linear_combination -R.u * h₁ + R.t * h₂ + (f.a*R.r + f.b*R.t) * hd

/-- Every improper automorphism is an involution. -/
theorem reflect_sq (f : Form) (hn : ∀ z : ℤ, z^2 ≠ f.disc) (R : M)
    (hd : R.det = -1) (he : f.act R = f) : R*R = 1 := by
  have ht := trace_zero f hn R hd he
  unfold M.det at hd
  apply M.ext
  · change R.r*R.r + R.s*R.t = 1
    linear_combination R.r * ht - hd
  · change R.r*R.s + R.s*R.u = 0
    linear_combination R.s * ht
  · change R.t*R.r + R.u*R.t = 0
    linear_combination R.t * ht
  · change R.t*R.s + R.u*R.u = 1
    linear_combination R.u * ht - hd

/-- A nonzero column of 1+R gives a fixed vector. -/
private lemma fixed {r s t u : ℤ} (hd : r*u-s*t = -1) (ht : r+u=0) :
    ∃ x y : ℤ, ¬(x=0 ∧ y=0) ∧ r*x+s*y=x ∧ t*x+u*y=y := by
  by_cases h : r = -1
  · refine ⟨s,u+1,by omega,?_,?_⟩
    · linear_combination s * ht
    · linear_combination u * ht - hd
  · refine ⟨r+1,t,by omega,?_,?_⟩
    · linear_combination r * ht - hd
    · linear_combination t * ht

/-- Divide out the content and complete the resulting column by Bézout. -/
private lemma fixed_basis {r s t u : ℤ} (hd : r*u-s*t = -1) (ht : r+u=0) :
    ∃ x y z w : ℤ, x*w-z*y=1 ∧ r*x+s*y=x ∧ t*x+u*y=y := by
  obtain ⟨X,Y,h,hX,hY⟩ := fixed hd ht
  have hg : (X.gcd Y : ℤ) ≠ 0 := by exact_mod_cast (Int.gcd_eq_zero_iff.not.mpr h)
  obtain ⟨x,hx⟩ := Int.gcd_dvd_left X Y
  obtain ⟨y,hy⟩ := Int.gcd_dvd_right X Y
  refine ⟨x,y,-X.gcdB Y,X.gcdA Y,?_,?_,?_⟩ <;> apply mul_left_cancel₀ hg
  · linear_combination -(Int.gcdA X Y) * hx - (Int.gcdB X Y) * hy - Int.gcd_eq_gcd_ab X Y
  · linear_combination hX - (r-1) * hx - s * hy
  · linear_combination hY - t * hx - (u-1) * hy

private lemma triangular {r s t u x y z w : ℤ}
    (hd : r*u-s*t = -1) (h : x*w-z*y=1) (hx : r*x+s*y=x) (hy : t*x+u*y=y) :
    ∃ m : ℤ, r*z+s*w = x*m-z ∧ t*z+u*w=y*m-w := by
  have he : x*(t*z+u*w) - y*(r*z+s*w) = -1 := by
    linear_combination -(t*z+u*w) * hx + (r*z+s*w) * hy + (x*w-z*y) * hd - h
  refine ⟨w*(r*z+s*w)-z*(t*z+u*w),?_,?_⟩
  · linear_combination -(r*z+s*w) * h + z * he
  · linear_combination -(t*z+u*w) * h + w * he

/-- Every marked reflection has an oriented basis with mirror parameter 0 or 1. -/
private lemma normalize_matrix (R : M) (hd : R.det = -1) (ht : R.r + R.u = 0) :
    ∃ (P : M) (m : ℤ), P.det=1 ∧ (m=0 ∨ m=1) ∧ R*P=P*mirror m := by
  unfold M.det at hd
  obtain ⟨x,y,z,w,h,hx,hy⟩ := fixed_basis hd ht
  obtain ⟨m,hz,hw⟩ := triangular hd h hx hy
  let k := -(m / 2)
  refine ⟨⟨x,z+x*k,y,w+y*k⟩,m+2*k,?_,by unfold k; omega,?_⟩
  · change x*(w+y*k)-(z+x*k)*y=1
    linear_combination h
  apply M.ext
  · change R.r*x+R.s*y = x*1+(z+x*k)*0
    simpa using hx
  · change R.r*(z+x*k)+R.s*(w+y*k) = x*(m+2*k)+(z+x*k)*(-1)
    linear_combination hz + k * hx
  · change R.t*x+R.u*y = y*1+(w+y*k)*0
    simpa using hy
  · change R.t*(z+x*k)+R.u*(w+y*k) = y*(m+2*k)+(w+y*k)*(-1)
    linear_combination hw + k * hy

theorem mirror_act (f : Form) {m : ℤ} (h : 2*f.b=m*f.a) : f.act (mirror m) = f := by
  obtain ⟨a,b,c⟩ := f
  change 2*b=m*a at h
  simp only [Form.act,mirror,Form.mk.injEq]
  refine ⟨by ring,?_,?_⟩
  · linear_combination -h
  · linear_combination -m * h

theorem normalize (f : Form) (hn : ∀ z : ℤ, z^2 ≠ f.disc) (R : M)
    (hd : R.det = -1) (he : f.act R = f) :
    ∃ (P : M) (m : ℤ), P.det = 1 ∧ (m=0 ∨ m=1) ∧ R*P = P*mirror m ∧
      2*(f.act P).b = m*(f.act P).a := by
  obtain ⟨P,m,hP,hm,hr⟩ := normalize_matrix R hd (trace_zero f hn R hd he)
  refine ⟨P,m,hP,hm,hr,?_⟩
  have H : (f.act P).act (mirror m) = f.act P := by
    rw [← Form.act_mul, ← hr, Form.act_mul, he]
  have hb := congrArg Form.b H
  generalize f.act P = g at hb ⊢
  simp only [Form.act,mirror] at hb
  linear_combination -hb

theorem normal_unique (f : Form) {m n : ℤ} (hm : m=0 ∨ m=1) (hn : n=0 ∨ n=1)
    (P : M) (hd : P.det=1) (he : mirror m * P = P * mirror n) :
    f.act P = f ∧ m=n := by
  obtain ⟨r,s,t,u⟩ := P
  have ht := congrArg M.t he
  have hs := congrArg M.s he
  change 0*r + (-1)*t = t*1 + u*0 at ht
  change 1*s + m*u = r*n + s*(-1) at hs
  change r*u-s*t=1 at hd
  have : t = 0 := by omega
  subst t
  rw [mul_zero, sub_zero] at hd
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [mul_one,one_mul,neg_mul,mul_neg] at hs <;>
    have : s = 0 := by omega
  all_goals
    subst s
    obtain ⟨a,b,c⟩ := f
    exact ⟨by simp [Form.act],by omega⟩

end GaussSecond.ClassicalProof
