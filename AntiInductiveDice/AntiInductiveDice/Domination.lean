import AntiInductiveDice.GaussianProfile
namespace AntiInductiveDice.Edge
open MeasureTheory Filter Topology Set
noncomputable section

def windowF (ψ : ℝ → ℂ) (n : ℕ) (u : ℝ) :=
  (Ioo 0 (Real.pi * Real.sqrt n)).indicator (fun x => kernelF ψ n u (scale x n))

def errF (ψ : ℝ → ℂ) (c : Coeff) (k n : ℕ) (u x : ℝ) :=
  (n:ℝ)^k * (windowF ψ n u x - profile c n u x)

private theorem fromG {f : ℝ → ℝ → ℝ} (h : G (fun p => f p.u p.x)) :
    ∃ m : ℕ, ∀ u ∈ Ico (0:ℝ) 1, ∀ x, |f u x| ≤ (2+x^2)^m := by
  obtain ⟨m,h⟩ := h
  obtain ⟨t,ht⟩ := (eventually_comap.mp h).exists
  exact ⟨m,fun u hu x => by simpa [K] using ht ⟨t,x,u,hu⟩ rfl⟩

private theorem profiles (c : Coeff) :
    (∃ m : ℕ, ∀ u ∈ Ico (0:ℝ) 1, ∀ x, |P0 c u x| ≤ (2+x^2)^m) ∧
    (∃ m : ℕ, ∀ u ∈ Ico (0:ℝ) 1, ∀ x, |P1 c u x| ≤ (2+x^2)^m) := by
  have hε : G (fun p => eps p.u) := Bound.of_le <| Eventually.of_forall fun p => by
    unfold eps; split <;> norm_num
  have hg := hε.sub ((constG 2).times uG)
  have hj := uG.times ((constG 1).sub uG)
  have hq := (hj.times ((constG 1).sub ((constG 2).times uG))).times (constG (1/6))
  have hh := ((hg.times (constG c.d)).add (constG (2*c.b))).add
    ((constG c.a).times (hj.sub (constG (1/6))))
  have hi := (constG (2*c.a*c.d)).sub (hg.times (constG (c.a^2/2)))
  constructor
  · exact fromG (f := P0 c) (hg.add ((constG (2*c.a)).times xG))
  · apply fromG
    refine (((hq.add (hh.times xG)).add (hi.times (xG.power 2))).sub
      ((constG (c.a^3/3)).times (xG.power 3))).eq ?_
    exact Eventually.of_forall fun p => by unfold P1 q ltwo lthree saw; ring

def Strict (ψ : ℝ → ℂ) := ∀ t ∈ Ioc (0:ℝ) Real.pi, ‖ψ t‖ < 1

variable {ψ : ℝ → ℂ} {c : Coeff} {δ : ℝ}
private theorem far_decay (hψ : Continuous ψ) (hs : Strict ψ)
    (hd : 0 < δ) (hπ : δ ≤ Real.pi) :
    ∃ r : ℝ, r < 0 ∧ ∀ t ∈ Icc δ Real.pi, ‖ψ t‖ ≤ Real.exp (r*t^2) := by
  obtain ⟨a,ha,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hπ)
    hψ.norm.continuousOn
  have ha' := hs a ⟨hd.trans_le ha.1,ha.2⟩
  let r := (‖ψ a‖-1)/16
  have hr : r < 0 := by unfold r; linarith
  refine ⟨r,hr,fun t ht => ?_⟩
  have ht2 : t^2 ≤ 16 := by nlinarith [hd.trans_le ht.1, ht.2.trans Real.pi_lt_four.le]
  refine (show ‖ψ t‖ ≤ ‖ψ a‖ from hmax ht).trans ?_
  have h1 := mul_le_mul_of_nonpos_left ht2 hr.le
  have h2 : r*16 = ‖ψ a‖-1 := by unfold r; ring
  linarith [Real.add_one_le_exp (r*t^2)]

private theorem weight_sum {u t : ℝ} (ht : 0 < t) (hp : t < Real.pi) (h : δ ≤ t)
    (hd : 0 < δ) : |realWeight u t|+|imagWeight u t| ≤ 2+8/δ := by
  have he : |eps u| ≤ 1 := by unfold eps; split <;> norm_num
  have hw := weight_bounds ht hp
  have hw' : |weight t| ≤ 4/δ := by
    rw [abs_of_nonneg hw.1]; exact hw.2.trans (by gcongr)
  have hsin := Real.abs_sin_le_one (u*t)
  have hcos := Real.abs_cos_le_one (u*t)
  change |eps u*Real.cos (u*t)-weight t*Real.sin (u*t)| +
    |eps u*Real.sin (u*t)+weight t*Real.cos (u*t)| ≤ _
  refine (add_le_add (abs_sub _ _) (abs_add_le _ _)).trans ?_
  simp only [abs_mul]
  rw [show (8:ℝ)/δ = 2*(4/δ) by ring]
  linarith [mul_le_mul he hcos (abs_nonneg _) zero_le_one,
    mul_le_mul he hsin (abs_nonneg _) zero_le_one,
    mul_le_mul hw' hsin (abs_nonneg _) (by positivity : 0 ≤ 4/δ),
    mul_le_mul hw' hcos (abs_nonneg _) (by positivity : 0 ≤ 4/δ)]

private theorem far_window {r : ℝ} (hd : 0 < δ)
    (hr : ∀ t ∈ Icc δ Real.pi, ‖ψ t‖ ≤ Real.exp (r*t^2))
    {n : ℕ} (hn : 0 < n) (u x : ℝ) (h : δ ≤ scale x n) :
    |windowF ψ n u x| ≤ (2+8/δ)*Real.exp (r*x^2) := by
  unfold windowF
  by_cases hx : x ∈ Ioo 0 (Real.pi * Real.sqrt n)
  · rw [indicator_of_mem hx]
    have hp := (div_lt_iff₀ (by positivity : 0 < Real.sqrt (n:ℝ))).mpr hx.2
    let t := scale x n
    have ht : 0 < t := hd.trans_le h
    have hb := pow_le_pow_left₀ (norm_nonneg _) (hr t ⟨h,hp.le⟩) n
    rw [← Real.exp_natCast_mul, show (n:ℝ)*(r*t^2)=r*x^2 by
      rw [← scale_sq x hn]; unfold t; ring] at hb
    have ha : ‖ψ t^n‖ ≤ Real.exp (r*x^2) := by rwa [norm_pow]
    unfold kernelF
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ha) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans ha) (abs_nonneg _))).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (weight_sum ht hp h hd) (by positivity)
  rw [indicator_of_notMem hx,abs_zero]
  positivity


def env (m k : ℕ) (r x : ℝ) := (2+x^2)^m*(x^2)^k*Real.exp (r*x^2)

private theorem far_bound (hc : c.r < 0) (hψ : Continuous ψ) (hs : Strict ψ)
    (hd : 0 < δ) (hπ : δ ≤ Real.pi) (k : ℕ) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧ (∀ x, 0 ≤ g x) ∧
    ∀ n : ℕ, 0 < n → ∀ u ∈ Ico (0:ℝ) 1, ∀ x, δ ≤ scale x n →
      |errF ψ c k n u x| ≤ g x := by
  obtain ⟨r,hr,hr'⟩ := far_decay hψ hs hd hπ
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := profiles c
  let g := fun x => (δ^2)⁻¹^k * ((2+8/δ)*env 0 k r x +
    (env a k c.r x + env b (k+1) c.r x))
  refine ⟨g,?_,fun x => by unfold g env; positivity,?_⟩
  · exact (((gaussInt hr 0 k).const_mul (2+8/δ)).add
      ((gaussInt hc a k).add (gaussInt hc b (k+1)))).const_mul _
  intro n hn u hu x h
  have hw := far_window hd hr' hn u x h
  have hP : |profile c n u x| ≤ Real.exp (c.r*x^2) *
      ((2+x^2)^a + x^2*(2+x^2)^b) := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [profile,abs_mul,Real.abs_exp]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (ha u hu x) ?_))
      (Real.exp_pos _).le
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ x^2/(n:ℝ))]
    exact mul_le_mul (div_le_self (sq_nonneg _) hn') (hb u hu x) (abs_nonneg _) (sq_nonneg _)
  have hn' : (n:ℝ) ≤ (δ^2)⁻¹*x^2 := by
    rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le h 2) (Nat.cast_nonneg n)).trans_eq
      (scale_sq x hn)
  rw [errF,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^k)]
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg n) hn' k)
    ((abs_sub _ _).trans (add_le_add hw hP)) (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold g env
  rw [mul_pow,pow_succ]
  ring

theorem local_err {k : ℕ} {x u : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n)
    (hp : scale x n < Real.pi) :
    |errF ψ c k n u x| =
      (n:ℝ)^k*|kernelF ψ n u (scale x n)-profile c n u x| := by
  have hm : x ∈ Ioo 0 (Real.pi * Real.sqrt n) :=
    ⟨hx,(div_lt_iff₀ (by positivity : 0 < Real.sqrt (n:ℝ))).mp hp⟩
  rw [errF,windowF,indicator_of_mem hm,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^k)]

theorem domination {k : ℕ} (hk : k ≤ 2) (hc : c.r < 0) (hψ : Continuous ψ)
    (hs : Strict ψ) (hp : ∀ᶠ t in 𝓝[>] 0, ψ t ≠ 0)
    (h : Expansion (fun t => Complex.log (ψ t)) c k) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
      (∀ n : ℕ, 0 < n → ∀ u ∈ Ico (0:ℝ) 1, ∀ x : ℝ, 0 < x →
        |errF ψ c k n u x| ≤ g x) ∧
      (k = 2 ∨ ∀ u : ℕ → ℝ, (∀ n, u n ∈ Ico (0:ℝ) 1) → ∀ x : ℝ, 0 < x →
        Tendsto (fun n => errF ψ c k n (u n) x) atTop (𝓝 0)) := by
  obtain ⟨m,l,hl,hz,hb⟩ := uniform_taylor hk hc hp h
  have hle := hl.eventually_le_const (show l 0 < |l 0|+1 by linarith [le_abs_self (l 0)])
  have hπ : ∀ᶠ t in 𝓝[>] (0:ℝ), t < Real.pi :=
    (gt_mem_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,hd,hd'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hb.and (hle.and hπ))
  change 0 < δ at hd
  obtain ⟨g,hg,hg0,hfar⟩ := far_bound hc hψ hs (lt_min hd Real.pi_pos) (min_le_right _ _) k
  let M := env m k (c.r/2)
  have hM : IntegrableOn M (Ioi 0) := gaussInt (by linarith : c.r/2 < 0) m k
  have hloc (n : ℕ) (hn : 0 < n) (u : ℝ) (hu : u ∈ Ico (0:ℝ) 1)
      (x : ℝ) (hx : 0 < x) (ht : scale x n < δ) :
      |errF ψ c k n u x| ≤ M x*l (scale x n) ∧ l (scale x n) ≤ |l 0|+1 := by
    have he := hd' (show scale x n ∈ Ioo 0 δ from ⟨by unfold scale; positivity,ht⟩)
    rw [local_err hx hn he.2.2]
    exact ⟨he.1 u hu x n hn (scale_sq x hn),he.2.1⟩
  refine ⟨fun x => M x*(|l 0|+1)+g x,(hM.mul_const _).add hg,?_,?_⟩
  · intro n hn u hu x hx
    have h0 : 0 ≤ M x := by unfold M env; positivity
    by_cases ht : scale x n < δ
    · obtain ⟨ha,ha'⟩ := hloc n hn u hu x hx ht
      exact (ha.trans (mul_le_mul_of_nonneg_left ha' h0)).trans (le_add_of_nonneg_right (hg0 x))
    exact (hfar n hn u hu x ((min_le_left _ _).trans (le_of_not_gt ht))).trans
      (le_add_of_nonneg_left (by positivity))
  rcases hz with hz|hz
  · exact Or.inl hz
  right
  intro u hu x hx
  have hs' : Tendsto (scale x) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨scale_zero x,by
      filter_upwards [eventually_gt_atTop 0] with n hn
      show 0 < scale x n
      unfold scale; positivity⟩
  have ht := (hl.tendsto.comp hs').const_mul (M x)
  rw [hz,mul_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_gt_atTop 0, (scale_zero x).eventually (gt_mem_nhds hd)] with n hn he
  rw [Real.norm_eq_abs]
  exact (hloc n hn _ (hu n) x hx he).1

end
end AntiInductiveDice.Edge
