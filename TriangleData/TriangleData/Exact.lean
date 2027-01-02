module
public import TriangleData.Basic
public import Mathlib.Data.Rat.Sqrt
@[expose] public section
namespace TriangleData.Exact

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def U (a b c : K) : K := b^2+c^2-a^2
def H (a b c : K) : K := (2*b*c)^2-U a b c ^ 2

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem heron (a b c : K) : H a b c = (a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c) := by
  unfold H U
  ring

theorem heron_pos {a b c : K} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    0 < H a b c ↔ a < b+c ∧ b < c+a ∧ c < a+b := by
  rw [heron]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · by_contra! h'
      have h1 : -a+b+c ≤ 0 := by linarith
      have h2 : 0 ≤ a-b+c := by linarith
      have h3 : 0 ≤ a+b-c := by linarith
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) h1) h2) h3)) h
    · by_contra! h'
      have h1 : 0 ≤ -a+b+c := by linarith
      have h2 : a-b+c ≤ 0 := by linarith
      have h3 : 0 ≤ a+b-c := by linarith
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) h1) h2) h3)) h
    · by_contra! h'
      have h1 : 0 ≤ -a+b+c := by linarith
      have h2 : 0 ≤ a-b+c := by linarith
      have h3 : a+b-c ≤ 0 := by linarith
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (by positivity) h1) h2) h3)) h
  · rintro ⟨h1,h2,h3⟩
    exact mul_pos (mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)) (by linarith)

-- Coordinates are displacement vectors, not an assumption of axis alignment.
def Realization (a b c : K) : Prop :=
  ∃ x y u v : K, x^2+y^2=c^2 ∧ u^2+v^2=b^2 ∧
    (x-u)^2+(y-v)^2=a^2 ∧ x*v-y*u ≠ 0

theorem det_sq {a b c x y u v : K}
    (hc : x^2+y^2=c^2) (hb : u^2+v^2=b^2)
    (ha : (x-u)^2+(y-v)^2=a^2) :
    (2*(x*v-y*u))^2=H a b c := by
  have dot : 2*(x*u+y*v)=U a b c := by unfold U; linear_combination hc+hb-ha
  unfold H
  rw [← dot]
  have ident : (2*(x*v-y*u))^2+(2*(x*u+y*v))^2=4*(x^2+y^2)*(u^2+v^2) := by ring
  rw [hc,hb] at ident
  linear_combination ident

theorem canonical_coordinates {a b c r : K} (hc : c ≠ 0)
    (hr : r^2 = H a b c) (h0 : r ≠ 0) :
    (U a b c/(2*c))^2+(r/(2*c))^2=b^2 ∧
    (c-U a b c/(2*c))^2+(0-r/(2*c))^2=a^2 ∧
    c*(r/(2*c))-0*(U a b c/(2*c)) ≠ 0 := by
  refine ⟨?_,?_,?_⟩
  · field_simp
    unfold H at hr
    linear_combination hr
  · field_simp
    unfold H at hr
    unfold U at hr ⊢
    linear_combination hr
  · simp only [zero_mul, sub_zero]
    exact mul_ne_zero hc (div_ne_zero h0 (mul_ne_zero (by norm_num) hc))

theorem canonical {a b c r : K} (hc : c ≠ 0)
    (hr : r^2 = H a b c) (h0 : r ≠ 0) :
    Realization a b c := by
  obtain ⟨hb,ha,hd⟩ := canonical_coordinates hc hr h0
  exact ⟨c,0,U a b c/(2*c),r/(2*c),by ring,hb,ha,hd⟩

theorem realization_iff_square {a b c : K} (hc : c ≠ 0) :
    Realization a b c ↔ 0 < H a b c ∧ ∃ r : K, r^2 = H a b c := by
  constructor
  · rintro ⟨x,y,u,v,hc',hb,ha,hdet⟩
    have eq := det_sq hc' hb ha
    exact ⟨eq ▸ sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hdet),
      ⟨2*(x*v-y*u),eq⟩⟩
  · rintro ⟨hp,r,hr⟩
    exact canonical hc hr (by rintro rfl; simp at hr; linarith)

/-- For the normalized representative, the two squared distances determine
the circumcenter without an angle or circle library. -/
theorem center_unique {c x y s t : K} (hc : c ≠ 0) (hy : y ≠ 0)
    (e1 : s^2+t^2 = (s-c)^2+t^2)
    (e2 : s^2+t^2 = (s-x)^2+(t-y)^2) :
    s=c/2 ∧ t=(x^2+y^2-c*x)/(2*y) := by
  have es : 2*c*s=c^2 := by linear_combination e1
  have hs : s=c/2 := by
    apply (eq_div_iff (by norm_num : (2:K) ≠ 0)).mpr
    apply mul_left_cancel₀ hc
    linear_combination es
  refine ⟨hs, (eq_div_iff (mul_ne_zero (by norm_num) hy)).mpr ?_⟩
  have es' : 2*s=c := by linarith only [(eq_div_iff (by norm_num : (2:K) ≠ 0)).mp hs]
  linear_combination e2 - x*es'

theorem center_exists_unique {c x y : K} (hc : c ≠ 0) (hy : y ≠ 0) :
    ∃! w : K × K, w.1^2+w.2^2=(w.1-c)^2+w.2^2 ∧
      w.1^2+w.2^2=(w.1-x)^2+(w.2-y)^2 := by
  refine ⟨(c/2,(x^2+y^2-c*x)/(2*y)),⟨?_,?_⟩,?_⟩
  · dsimp; ring
  · dsimp; field_simp; ring
  · rintro ⟨s,t⟩ ⟨e1,e2⟩
    obtain ⟨hs,ht⟩ := center_unique hc hy e1 e2
    exact Prod.ext hs ht

theorem radius_identity {a b c x y s t : K}
    (hb : x^2+y^2=b^2) (ha : (x-c)^2+y^2=a^2)
    (hs : 2*s=c) (ht : 2*y*t=b^2-c*x) :
    (s^2+t^2)*(4*c^2*y^2)=(a*b*c)^2 := by
  have e : 4*y^2*(s^2+t^2)=a^2*b^2 := by
    have h1 : (2*s)^2=c^2 := congrArg (fun z : K => z^2) hs
    have h2 : (2*y*t)^2=(b^2-c*x)^2 := congrArg (fun z : K => z^2) ht
    linear_combination y^2*h1 + h2 + b^2*ha + (c^2-b^2)*hb
  linear_combination c^2*e

theorem normalized_radius_sq {a b c x y : K} (hc : c ≠ 0) (hy : y ≠ 0)
    (hb : x^2+y^2=b^2) (ha : (x-c)^2+y^2=a^2) :
    (c/2)^2+((b^2-c*x)/(2*y))^2=(a*b*c)^2/H a b c := by
  have hdet : (2*(c*y-0*x))^2=H a b c :=
    det_sq (by ring : c^2+0^2=c^2) hb (by linear_combination ha)
  have he : 4*c^2*y^2=H a b c := by linear_combination hdet
  have hn : H a b c ≠ 0 := by
    rw [← he]
    positivity
  apply (eq_div_iff hn).mpr
  rw [← he]
  apply radius_identity hb ha
  · ring
  · field_simp

def check (a b c p q r : ℚ) : Bool :=
  decide (0<a ∧ 0<b ∧ 0<c ∧ 0<H a b c ∧
    2*b*c*p = U a b c ∧ 2*c*a*q = U b c a ∧ 2*a*b*r = U c a b)

def reference (a b c p q r : ℚ) : Bool :=
  decide (0<a ∧ 0<b ∧ 0<c ∧ a<b+c ∧ b<c+a ∧ c<a+b ∧
    p=U a b c/(2*b*c) ∧ q=U b c a/(2*c*a) ∧ r=U c a b/(2*a*b))

/-- Clear all denominators once. The executable core uses integers only. -/
def checkInt (a b c p q r : ℚ) : Bool :=
  let A := a.num * (b.den : Int) * (c.den : Int)
  let B := b.num * (c.den : Int) * (a.den : Int)
  let C := c.num * (a.den : Int) * (b.den : Int)
  decide (0<A ∧ 0<B ∧ 0<C ∧ A<B+C ∧ B<C+A ∧ C<A+B ∧
    2*B*C*p.num = (B^2+C^2-A^2)*(p.den : Int) ∧
    2*C*A*q.num = (C^2+A^2-B^2)*(q.den : Int) ∧
    2*A*B*r.num = (A^2+B^2-C^2)*(r.den : Int))

theorem check_eq_reference (a b c p q r : ℚ) : check a b c p q r = reference a b c p q r := by
  unfold check reference
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨ha,hb,hc,hH,hp,hq,hr⟩
    obtain ⟨h1,h2,h3⟩ := (heron_pos ha hb hc).mp hH
    exact ⟨ha,hb,hc,h1,h2,h3,
      (eq_div_iff (by positivity)).mpr (by linear_combination hp),
      (eq_div_iff (by positivity)).mpr (by linear_combination hq),
      (eq_div_iff (by positivity)).mpr (by linear_combination hr)⟩
  · rintro ⟨ha,hb,hc,h1,h2,h3,hp,hq,hr⟩
    exact ⟨ha,hb,hc,(heron_pos ha hb hc).mpr ⟨h1,h2,h3⟩,
      by linear_combination (eq_div_iff (by positivity : 2*b*c ≠ 0)).mp hp,
      by linear_combination (eq_div_iff (by positivity : 2*c*a ≠ 0)).mp hq,
      by linear_combination (eq_div_iff (by positivity : 2*a*b ≠ 0)).mp hr⟩

private theorem num_eq (a : ℚ) : (a.num : ℚ) = a * (a.den : ℚ) :=
  (div_eq_iff (by exact_mod_cast a.den_nz)).mp (Rat.num_div_den a)

private theorem scaled_num (a b c : ℚ) :
    ((a.num * (b.den : Int) * (c.den : Int) : Int) : ℚ) =
      a * ((a.den : ℚ) * (b.den : ℚ) * (c.den : ℚ)) := by
  push_cast
  rw [num_eq a]
  ring

private theorem int_pos_scale {A : Int} {a D : ℚ} (hD : 0<D)
    (hA : (A:ℚ)=a*D) : 0<A ↔ 0<a := by
  have e : 0 < A ↔ 0 < (A:ℚ) := by exact_mod_cast Iff.rfl
  rw [e,hA]
  exact mul_pos_iff_of_pos_right hD

private theorem int_lt_scale {A B C : Int} {a b c D : ℚ} (hD : 0<D)
    (hA : (A:ℚ)=a*D) (hB : (B:ℚ)=b*D) (hC : (C:ℚ)=c*D) :
    A<B+C ↔ a<b+c := by
  have e : A<B+C ↔ (A:ℚ)<(B:ℚ)+(C:ℚ) := by exact_mod_cast Iff.rfl
  rw [e,hA,hB,hC,← add_mul]
  exact mul_lt_mul_iff_left₀ hD

private theorem int_cos_scale {A B C : Int} {a b c p D : ℚ} (hD : 0<D)
    (hA : (A:ℚ)=a*D) (hB : (B:ℚ)=b*D) (hC : (C:ℚ)=c*D) :
    2*B*C*p.num = (B^2+C^2-A^2)*(p.den : Int) ↔ 2*b*c*p = U a b c := by
  have e : (2*B*C*p.num = (B^2+C^2-A^2)*(p.den : Int)) ↔
      2*(B:ℚ)*(C:ℚ)*(p.num:ℚ)=((B:ℚ)^2+(C:ℚ)^2-(A:ℚ)^2)*(p.den:ℚ) := by
    exact_mod_cast Iff.rfl
  rw [e,hA,hB,hC,num_eq p]
  unfold U
  constructor
  · intro h
    apply mul_left_cancel₀ (show D^2*(p.den:ℚ) ≠ 0 by positivity)
    linear_combination h
  · intro h
    linear_combination D^2*(p.den:ℚ)*h

theorem checkInt_eq_check (a b c p q r : ℚ) : checkInt a b c p q r = check a b c p q r := by
  unfold checkInt check
  dsimp only
  apply decide_eq_decide.mpr
  let D : ℚ := (a.den:ℚ)*(b.den:ℚ)*(c.den:ℚ)
  have hD : 0<D := by dsimp [D]; positivity
  let A : Int := a.num*(b.den:Int)*(c.den:Int)
  let B : Int := b.num*(c.den:Int)*(a.den:Int)
  let C : Int := c.num*(a.den:Int)*(b.den:Int)
  have hA : (A:ℚ)=a*D := scaled_num a b c
  have hB : (B:ℚ)=b*D := by dsimp [B,D]; rw [scaled_num b c a]; ring
  have hC : (C:ℚ)=c*D := by dsimp [C,D]; rw [scaled_num c a b]; ring
  change (0<A ∧ 0<B ∧ 0<C ∧ A<B+C ∧ B<C+A ∧ C<A+B ∧
    2*B*C*p.num = (B^2+C^2-A^2)*(p.den:Int) ∧
    2*C*A*q.num = (C^2+A^2-B^2)*(q.den:Int) ∧
    2*A*B*r.num = (A^2+B^2-C^2)*(r.den:Int)) ↔ _
  rw [int_pos_scale hD hA,int_pos_scale hD hB,int_pos_scale hD hC,
      int_lt_scale hD hA hB hC,int_lt_scale hD hB hC hA,int_lt_scale hD hC hA hB,
      int_cos_scale hD hA hB hC,int_cos_scale hD hB hC hA,int_cos_scale hD hC hA hB]
  constructor
  · rintro ⟨ha,hb,hc,h1,h2,h3,hp,hq,hr⟩
    exact ⟨ha,hb,hc,(heron_pos ha hb hc).mpr ⟨h1,h2,h3⟩,hp,hq,hr⟩
  · rintro ⟨ha,hb,hc,hH,hp,hq,hr⟩
    obtain ⟨h1,h2,h3⟩ := (heron_pos ha hb hc).mp hH
    exact ⟨ha,hb,hc,h1,h2,h3,hp,hq,hr⟩

/-- This is an exact predicate, not a total rational square-root convention. -/
def rationalCheck (a b c : ℚ) : Bool :=
  decide (0 < H a b c ∧ (Rat.sqrt (H a b c))^2 = H a b c)

theorem rationalCheck_iff {a b c : ℚ} (hc : c ≠ 0) :
    rationalCheck a b c = true ↔ Realization a b c := by
  rw [rationalCheck, decide_eq_true_eq, realization_iff_square hc]
  simp only [pow_two, Rat.exists_mul_self]

/-- Return the coordinates of Z, with X=(0,0), Y=(c,0). No bogus
square root is returned for a nonsquare or a degenerate triangle. -/
def rationalCoords? (a b c : ℚ) : Option (ℚ × ℚ) :=
  if 0<a ∧ 0<b ∧ 0<c ∧ rationalCheck a b c = true then
    some (U a b c/(2*c),Rat.sqrt (H a b c)/(2*c))
  else none

theorem rationalCoords_spec {a b c x y : ℚ} (h : rationalCoords? a b c = some (x,y)) :
    0<a ∧ 0<b ∧ 0<c ∧ x^2+y^2=b^2 ∧ (c-x)^2+y^2=a^2 ∧ 0<y := by
  unfold rationalCoords? at h
  split at h
  next hh =>
    obtain ⟨ha,hb,hc,hr⟩ := hh
    have eq : (U a b c/(2*c), Rat.sqrt (H a b c)/(2*c)) = (x,y) := Option.some.inj h
    have ex := congrArg Prod.fst eq
    have ey := congrArg Prod.snd eq
    rw [rationalCheck,decide_eq_true_eq] at hr
    have hroot : 0 < Rat.sqrt (H a b c) := by
      have hn := Rat.sqrt_nonneg (H a b c)
      by_contra! hle
      have hz := le_antisymm hle hn
      rw [hz] at hr
      norm_num at hr
      linarith only [hr.1,hr.2]
    obtain ⟨h1,h2,_⟩ := canonical_coordinates hc.ne' hr.2 hroot.ne'
    change U a b c/(2*c) = x at ex
    change Rat.sqrt (H a b c)/(2*c) = y at ey
    rw [ex,ey] at h1 h2
    refine ⟨ha,hb,hc,h1,by simpa [zero_sub] using h2,?_⟩
    rw [← ey]
    exact div_pos hroot (by positivity)
  next hh => simp at h

theorem rationalCoords_complete {a b c : ℚ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h : Realization a b c) : ∃ z, rationalCoords? a b c = some z := by
  have hr := (rationalCheck_iff hc.ne').mpr h
  exact ⟨(U a b c/(2*c),Rat.sqrt (H a b c)/(2*c)), by simp [rationalCoords?,ha,hb,hc,hr]⟩

theorem cosine_bounds {a b c p : K} (hb : 0<b) (hc : 0<c)
    (hH : 0<H a b c) (hp : 2*b*c*p=U a b c) : -1<p ∧ p<1 := by
  have hbc : 0 < 2*b*c := by positivity
  unfold H at hH
  rw [← hp, mul_pow] at hH
  have hsq : p^2 < 1 := by
    by_contra! h
    have e := mul_nonneg (sq_nonneg (2*b*c)) (sub_nonneg.mpr h)
    nlinarith only [e,hH]
  constructor
  · by_contra! h
    have e := mul_nonneg (show 0 ≤ -1-p by linarith) (show 0 ≤ 1-p by linarith)
    nlinarith only [e,hsq]
  · by_contra! h
    have e := mul_nonneg (show 0 ≤ p-1 by linarith) (show 0 ≤ p+1 by linarith)
    nlinarith only [e,hsq]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem H_cyclic (a b c : K) : H a b c = H b c a := by
  unfold H U
  ring

end TriangleData.Exact
