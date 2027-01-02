import AntiInductiveDice.Smooth
import AntiInductiveDice.MomentsTaylor
import AntiInductiveDice.Correction
namespace AntiInductiveDice.Edge
open Filter Topology MeasureTheory
noncomputable section

def eps (u : ℝ) : ℝ := if u = 0 then 0 else 1
def saw (u : ℝ) := eps u - 2*u
def q (u : ℝ) := u*(1-u)*(1-2*u)/6
def ltwo (c : Coeff) (u : ℝ) := saw u*c.d + 2*c.b + c.a*(u*(1-u)-1/6)
def lthree (c : Coeff) (u : ℝ) := 2*c.a*c.d - saw u*c.a^2/2

def P0 (c : Coeff) (u x : ℝ) := saw u + 2*c.a*x^2
def P1 (c : Coeff) (u x : ℝ) :=
  q u + ltwo c u*x^2 + lthree c u*x^4 - c.a^3/3*x^6
def profile (c : Coeff) (n : ℕ) (u x : ℝ) :=
  Real.exp (c.r*x^2) * (P0 c u x + x^2/(n:ℝ)*P1 c u x)

def kernelF (ψ : ℝ → ℂ) (n : ℕ) (u t : ℝ) :=
  realWeight u t*(ψ t^n).re + imagWeight u t*(ψ t^n).im

private theorem kernel_form {ψ : ℝ → ℂ} {t A B : ℝ} (hp : ψ t ≠ 0)
    (hr : (Complex.log (ψ t)).re = t^2*A)
    (hi : (Complex.log (ψ t)).im = t^3*B)
    {n : ℕ} {x : ℝ} (hx : (n:ℝ)*t^2=x^2) (u : ℝ) :
    let W := x^2*B-u
    kernelF ψ n u t = Real.exp (A*x^2) * (eps u*Real.cos (t*W) +
      t*weight t*W*Real.sinc (t*W)) := by
  have he : ψ t ^ n = Complex.exp ((n:ℂ)*Complex.log (ψ t)) := by
    rw [Complex.exp_natCast_mul,Complex.exp_log hp]
  have hs : ∀ z : ℝ, z*Real.sinc z = Real.sin z := by
    intro z; by_cases h : z = 0
    · simp [h]
    rw [Real.sinc_of_ne_zero h,mul_div_cancel₀ _ h]
  dsimp only
  rw [kernelF,he,Complex.exp_im,Complex.exp_re,Complex.mul_re,Complex.mul_im,
    Complex.natCast_re,Complex.natCast_im,hr,hi,zero_mul,zero_mul,sub_zero,add_zero,
    show (n:ℝ)*(t^2*A)=A*x^2 by rw [← hx]; ring,
    show (n:ℝ)*(t^3*B)=t*(x^2*B) by rw [← hx]; ring]
  rw [show t*weight t*(x^2*B-u)*Real.sinc (t*(x^2*B-u)) =
      weight t*(t*(x^2*B-u)*Real.sinc (t*(x^2*B-u))) by ring,hs,
      mul_sub,Real.cos_sub,Real.sin_sub,mul_comm t u]
  unfold realWeight imagWeight eps
  ring

private theorem polynomial_id (c : Coeff) (x u : ℝ) :
    let W := x^2*c.a-u
    eps u * (-(1/2)*W^2) + (2*(x^2*c.b) + -(1/6)*W + 2*W*(-(1/6)*W^2)) +
      c.d*x^2*(eps u+2*W) = P1 c u x := by
  dsimp only [P1,q,ltwo,lthree,saw,eps]
  split_ifs with h
  · subst u; ring
  ring

def base (c : Coeff) (x : ℝ) := Real.exp (c.r/2*x^2)
def localF (A B : ℝ → ℝ) (c : Coeff) (p : Pt) :=
  let W := p.x^2*B p.t-p.u
  Real.exp ((A p.t-c.r/2)*p.x^2) * (eps p.u*Real.cos (p.t*W) +
      p.t*weight p.t*W*Real.sinc (p.t*W))

set_option maxHeartbeats 900000 in
private theorem localJet {A B : ℝ → ℝ} {c : Coeff} (hc : c.r < 0)
    {e : Pt → ℝ} (he : Rate e)
    (hA : Jet e (fun p => A p.t) (fun _ => c.r) (fun _ => c.d))
    (hB : Jet e (fun p => B p.t) (fun _ => c.a) (fun _ => c.b))
    (hneg : ∀ᶠ p in near, A p.t ≤ c.r/2) :
    Jet e (localF A B c) (fun p => base c p.x*P0 c p.u p.x)
      (fun p => base c p.x*P1 c p.u p.x) := by
  have ha : Jet e (fun p => (A p.t-c.r/2)*p.x^2)
      (fun p => c.r/2*p.x^2) (fun p => c.d*p.x^2) :=
    ((hA.sub ((constG (c.r/2)).jet he)).mul (xG.jet he) he).replace (by simp)
      (fun p => by ring) (fun p => by ring)
  have ha' := ha.exp he (by
    filter_upwards [hneg] with p h; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg _))
    (fun p => mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  have hw : Jet e (fun p => p.x^2*B p.t-p.u) (fun p => p.x^2*c.a-p.u)
      (fun p => p.x^2*c.b) :=
    (((xG.jet he).mul hB he).sub (uG.jet he)).replace (by simp) (by simp) (by simp)
  have hε : G (fun p => eps p.u) := Bound.of_le <| Eventually.of_forall fun p => by
    unfold eps; split <;> norm_num
  have ht := ((hε.jet he).mul (hw.cos he) he).add
    (((weight_jet he).mul hw he).mul (hw.sinc he) he)
  refine (ha'.mul ht he).replace (Eventually.of_forall fun p => rfl) ?_ ?_
  · intro p; unfold base P0 saw; ring
  · intro p
    have hp := polynomial_id c p.x p.u
    dsimp only at hp
    rw [← hp]; unfold base; ring


/-- The estimate holds for every x and every lattice translate in [0,1).
The multiplier l is continuous from the right. It vanishes at zero for
k = 0, 1, and is bounded at zero for k = 2. -/
theorem uniform_taylor {ψ : ℝ → ℂ} {c : Coeff} {k : ℕ}
    (hk : k ≤ 2) (hc : c.r < 0) (hp : ∀ᶠ t in 𝓝[>] 0, ψ t ≠ 0)
    (h : Expansion (fun t => Complex.log (ψ t)) c k) :
    ∃ (m : ℕ) (l : ℝ → ℝ), ContinuousWithinAt l (Set.Ioi 0) 0 ∧
      (k = 2 ∨ l 0 = 0) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (u : ℝ), u ∈ Set.Ico (0:ℝ) 1 →
        ∀ (x : ℝ) (n : ℕ), 0 < n → (n:ℝ)*t^2 = x^2 →
        (n:ℝ)^k * |kernelF ψ n u t - profile c n u x| ≤
          ((2+x^2)^m * (x^2)^k * base c x) * l t := by
  obtain ⟨U,V,hU,hV,hzero,hz⟩ := h
  let l := fun t : ℝ => t^(4-2*k) + |U t| + |V t|
  have hl : ContinuousWithinAt l (Set.Ioi 0) 0 := by unfold l; fun_prop
  have hl0 : k = 2 ∨ l 0 = 0 := by
    by_cases h : k = 2
    · exact Or.inl h
    simp [l,zero_pow (show 4-2*k ≠ 0 by omega),(hzero.resolve_left h).1,(hzero.resolve_left h).2]
  let E := fun t : ℝ => t^(2*k)*l t
  let e : Pt → ℝ := fun p => E p.t
  have hE (t : ℝ) : E t = t^4+t^(2*k)*|U t|+t^(2*k)*|V t| := by
    unfold E l
    rw [mul_add,mul_add,← pow_add,show 2*k+(4-2*k)=4 by omega]
  have he : Rate e := by
    have hcE : ContinuousWithinAt E (Set.Ioi 0) 0 := by unfold E; fun_prop
    have hz' : E 0 = 0 := by
      rcases hl0 with rfl|h
      · norm_num [E]
      · simp [E,h]
    refine ⟨tlim.eventually (hcE.eventually_le_const (by rw [hz']; norm_num)),?_⟩
    filter_upwards [smallT] with p ht
    unfold e T
    rw [hE]
    have := ht.1
    nlinarith only [show 0 ≤ p.t^(2*k)*|U p.t| by positivity,
      show 0 ≤ p.t^(2*k)*|V p.t| by positivity]
  let A := fun t : ℝ => c.r+t^2*c.d+t^(2*k)*U t
  let B := fun t : ℝ => c.a+t^2*c.b+t^(2*k)*V t
  have hA : Jet e (fun p => A p.t) (fun _ => c.r) (fun _ => c.d) := by
    refine ⟨constG _,constG _,Bound.of_le ?_⟩
    filter_upwards [smallT] with p h
    have ht := h.1
    unfold A T e
    rw [hE,add_sub_cancel_left,abs_mul,abs_of_nonneg (by positivity : 0 ≤ p.t^(2*k))]
    linarith [show 0 ≤ p.t^(2*k)*|V p.t| by positivity,pow_nonneg ht.le 4]
  have hB : Jet e (fun p => B p.t) (fun _ => c.a) (fun _ => c.b) := by
    refine ⟨constG _,constG _,Bound.of_le ?_⟩
    filter_upwards [smallT] with p h
    have ht := h.1
    unfold B T e
    rw [hE,add_sub_cancel_left,abs_mul,abs_of_nonneg (by positivity : 0 ≤ p.t^(2*k))]
    linarith [show 0 ≤ p.t^(2*k)*|U p.t| by positivity,pow_nonneg ht.le 4]
  have hca : ContinuousWithinAt A (Set.Ioi 0) 0 := by unfold A; fun_prop
  have ha0 : A 0 = c.r := by
    rcases hzero with rfl|h
    · norm_num [A]
    · simp [A,h.1]
  have hneg : ∀ᶠ p in near, A p.t ≤ c.r/2 :=
    tlim.eventually (hca.eventually_le_const (by rw [ha0]; linarith))
  obtain ⟨m,hm⟩ := (localJet hc he hA hB hneg).rem
  refine ⟨m,l,hl,hl0,?_⟩
  filter_upwards [hp,hz,eventually_comap.mp hm] with t ht hlog hh
  intro u hu x n hn hx
  let p : Pt := ⟨t,x,u,hu⟩
  have hker : kernelF ψ n u t = base c x * localF A B c p := by
    rw [kernel_form ht (A := A t) (B := B t) hlog.1 hlog.2 hx]
    simp only [base,localF,p,← mul_assoc,← Real.exp_add]
    rw [show c.r/2*x^2+(A t-c.r/2)*x^2=A t*x^2 by ring]
  have hpr : profile c n u x =
      base c x * (base c x * P0 c u x + t^2*(base c x * P1 c u x)) := by
    rw [profile,show x^2/(n:ℝ)=t^2 by rw [← hx]; field_simp]
    unfold base
    rw [show c.r*x^2=c.r/2*x^2+c.r/2*x^2 by ring,Real.exp_add]
    ring
  have hb : 0 < base c x := Real.exp_pos _
  rw [hker,hpr,← mul_sub,abs_mul,abs_of_pos hb]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hh p rfl) hb.le)
    (by positivity : 0 ≤ (n:ℝ)^k)).trans_eq ?_
  change (n:ℝ)^k * (base c x * ((2+x^2)^m * (t^(2*k)*l t))) = _
  rw [pow_mul,← hx,mul_pow]; ring

end
end AntiInductiveDice.Edge
