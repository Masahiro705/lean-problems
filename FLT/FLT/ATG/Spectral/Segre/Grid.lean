-- Consolidated from FLTspeedrun proof-lines for lean-problems/FLT (Apache-2.0). See NOTICE.
module
public import FLT.ATG.Spectral.Segre.Roof
public import FLT.ATG.Spectral.Angle
public import FLT.ATG.Spectral.Profile.ProductBinary

section
-- Revised for ShortFLT9, adapted from OpenAI.
@[expose] public noncomputable section
namespace OAI.NumberTheory.Beal.Segre
open Cone Profile MeasureTheory Set
/-- Data for the profile comparison. The input and output roofs share the
same heights `h`; the input score on each line is `s`, and the output
score is twice the input score, discounted by `e`. -/
structure Mesh where
  J : Type
  [fin : Fintype J] [ne : Nonempty J]
  h : J → ℝ
  s : J → ℝ
  e : J → ℝ
  inj : Function.Injective h
  hpos : ∀ j, 0 < h j
  spos : ∀ j, 0 < s j
  enonneg : ∀ j, 0 ≤ e j
  ele : ∀ j, e j ≤ s j
attribute [instance] Mesh.fin Mesh.ne
namespace Mesh
variable (M : Mesh)
def so (j : M.J) : ℝ := 2 * M.s j - M.e j
lemma sopos (j : M.J) : 0 < M.so j := by
  unfold so; linarith [M.spos j, M.ele j]

def G : ℝ → ℝ := roof M.h M.s
def F : ℝ → ℝ := roof M.h M.so
def G2 (r : ℝ) : ℝ := 2 * M.G r
def residual (w : ℝ → ℝ) (r : ℝ) : ℝ := max 0 (2 * M.F r - w r)
lemma radial_G : Radial 0 M.G := radial_roof M.h M.s M.spos
lemma radial_F : Radial 0 M.F := radial_roof M.h M.so M.sopos
lemma radial_G2 : Radial 0 M.G2 := by
  unfold G2
  simpa using M.radial_G.const_mul (show (0:ℝ) ≤ 2 by norm_num)

lemma radial_residual {w : ℝ → ℝ} (hw : Radial 0 w) : Radial 0 (M.residual w) := by
  have h : Radial 0 (fun r => 2 * M.F r) := by
    simpa using M.radial_F.const_mul (show (0:ℝ) ≤ 2 by norm_num)
  exact h.of_le (measurable_const.max (h.measurable.sub hw.measurable))
    (fun _ _ => le_max_left ..)
    (fun _ hr => max_le (h.le hr) (sub_le_self _ (hw.le hr)))

lemma residual_mid (w : ℝ → ℝ) (r : ℝ) : M.F r ≤ (1 - 1/2)*w r + (1/2)*M.residual w r := by
  linarith [show 2*M.F r - w r ≤ M.residual w r from le_max_right ..]

/-- Integrated exposure before multiplying by sector mass. -/
def exposure (j : M.J) : ℝ := ∫ r, load M.h M.s j r ∂logHaar
lemma exposure_nonneg (j : M.J) : 0 ≤ M.exposure j :=
  integral_nonneg_of_ae (logHaar_ae_pos.mono fun _ hr => load_nonneg _ _ _ hr)

/-- Exposure-weighted gain. -/
def gain : ℝ := ∑ j, M.e j * M.exposure j

/-- Energy error of one line. -/
def gap (j : M.J) (r : ℝ) : ℝ := r*M.G r - (r*M.h j - M.s j)
lemma gap_nonneg (j : M.J) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ M.gap j r := by
  unfold gap G
  rcases hr.eq_or_lt with rfl | hr
  · simpa using (M.spos j).le
  · rw [sub_nonneg, ← div_le_iff₀' hr, sub_div, mul_div_cancel_left₀ _ hr.ne']
    exact line_le_roof ..

/-- Every possible discounted-line problem in a product estimate occurs
inside the target output window (wide middle sector, band `D`, height `t`).
There the target window's energy covers twice the discount. -/
def Fits (g : Angle) (D : Band) (t : ℝ) : Prop :=
  ∀ x ∈ g.left, ∀ y ∈ g.right, ∀ z r₁ r₂ r : ℝ,
    0 ≤ r₁ → 0 ≤ r₂ → 0 < r → r₁ + r₂ = r → r₁*x + r₂*y = r*z →
    ∀ j, M.gap j r₁ + M.gap j r₂ < M.e j →
      z ∈ Ioo g.wide.lo g.wide.hi ∧ r ∈ D ∧ 2 * M.e j ≤ r * t

variable {M} {g : Angle} {D : Band} {t : ℝ}
/-- Residual-output profile is supplied by inputs at twice their roof. -/
lemma Fits.energy (h : M.Fits g D t) (K : Sector) {w : ℝ → ℝ} (hw : Radial 0 w)
    (ok : ∀ z ∈ K, z ∈ Ioo g.wide.lo g.wide.hi → ∀ r ∈ D, t ≤ w r) :
    EnergyLe g.left g.right K M.G2 M.G2 (M.residual w) := by
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  unfold residual G2
  rw [mul_max_of_nonneg _ _ hr.le, mul_zero, max_le_iff]
  have hn : 0 ≤ r₁ * (2 * M.G r₁) + r₂ * (2 * M.G r₂) :=
    add_nonneg (mul_nonneg h₁ (mul_nonneg zero_le_two (roof_nonneg ..)))
      (mul_nonneg h₂ (mul_nonneg zero_le_two (roof_nonneg ..)))
  refine ⟨hn, ?_⟩
  unfold F
  have hw0 : 0 ≤ r * w r := mul_nonneg hr.le (hw.le hr)
  rcases roof_choice M.h M.so r with he | ⟨j,he⟩
  · nlinarith
  have hh : 2 * M.e j ≤ 2 * (M.gap j r₁ + M.gap j r₂) + r * w r := by
    rcases lt_or_ge (M.gap j r₁ + M.gap j r₂) (M.e j) with ha | ha
    · obtain ⟨hz',hr',he'⟩ := h x hx y hy z _ _ _ h₁ h₂ hr hadd hs j ha
      exact he'.trans ((mul_le_mul_of_nonneg_left (ok z hz hz' r hr') hr.le).trans
        (le_add_of_nonneg_left (mul_nonneg zero_le_two
          (add_nonneg (M.gap_nonneg j h₁) (M.gap_nonneg j h₂)))))
    · exact (mul_le_mul_of_nonneg_left ha zero_le_two).trans (le_add_of_nonneg_right hw0)
  rw [he, mul_sub, mul_left_comm, mul_sub, mul_div_cancel₀ _ hr.ne', so]
  unfold gap at hh
  subst r
  linear_combination hh

/-- Lower bound on gain from one paying line active at each r in a band. -/
lemma gain_ge (M : Mesh) (A : Band) (c : ℝ)
    (h : ∀ r ∈ A, ∃ j, M.G r = M.h j - M.s j / r ∧ c * r ≤ M.e j) :
    A.len * c ≤ M.gain := by
  classical
  let p (j : M.J) (r : ℝ) := M.e j * load M.h M.s j r
  have hp (j) : Integrable (p j) logHaar :=
    (Segre.exposure _ _ M.inj j (M.hpos j) (M.spos j)).1.const_mul _
  have hn (j) {r : ℝ} (hr : 0 < r) : 0 ≤ p j r := mul_nonneg (M.enonneg j) (load_nonneg _ _ _ hr)
  calc
    _ = ∫ r, (A : Set ℝ).indicator (fun _ => c) r ∂logHaar := by
        rw [integral_indicator A.measurableSet, setIntegral_const, A.logHaar_real, smul_eq_mul]
    _ ≤ ∫ r, ∑ j, p j r ∂logHaar := by
        apply integral_mono_ae
        · exact (integrable_indicator_iff A.measurableSet).mpr
            (integrableOn_const A.logHaar_lt_top.ne eNorm_ne_top)
        · exact integrable_finsetSum _ fun j _ => hp j
        · filter_upwards [logHaar_ae_pos] with r hr
          by_cases hr' : r ∈ (A : Set ℝ)
          · obtain ⟨j,hj,hc⟩ := h r hr'
            unfold G at hj
            refine le_trans ?_ (Finset.single_le_sum (fun i _ => hn i hr) (Finset.mem_univ j))
            unfold p
            rw [indicator_of_mem hr', load, ite_eq_left hj, ← div_eq_mul_inv]
            exact (le_div_iff₀ hr).mpr hc
          · simp_all [Finset.sum_nonneg]
    _ = _ := by
        rw [integral_finsetSum _ (fun j _ => hp j)]
        simp only [p, integral_const_mul, gain, exposure]
end Mesh
end OAI.NumberTheory.Beal.Segre
end
end

section
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
namespace OAI.NumberTheory.Beal.Segre
open Real Set Filter
open scoped Topology
namespace Mesh
private structure Small (g : Angle) (D : Band) (d : ℝ) : Prop where
  pos : 0 < d
  dlo : 8*d < D.lo
  width : D.lo/2 + 4*d < D.hi/2 - 4*d
  low : 12*d < D.lo * (g.left.lo + g.right.lo - 2*g.wide.lo)
  high : 12*d < D.lo * (2*g.wide.hi - (g.left.hi + g.right.hi))

variable {g : Angle} {D : Band} {d t : ℝ}
private lemma margin_lo (g : Angle) : 0 < g.left.lo + g.right.lo - 2*g.wide.lo := by
  linarith [g.mean_lo]

private lemma margin_hi (g : Angle) : 0 < 2*g.wide.hi - (g.left.hi + g.right.hi) := by
  linarith [g.mean_hi]

private lemma eventually_small (g : Angle) (D : Band) : ∀ᶠ d in 𝓝[>] 0, Small g D d := by
  have H (m a : ℝ) (ha : 0 < a) : ∀ᶠ d in 𝓝[>] 0, m*d < a :=
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_mul m)).eventually
      (gt_mem_nhds (by simpa using ha))
  filter_upwards [self_mem_nhdsWithin,
    H 8 _ D.pos, H 16 _ (sub_pos.mpr D.lt),
    H 12 _ (mul_pos D.pos (margin_lo g)),
    H 12 _ (mul_pos D.pos (margin_hi g))] with d h1 h2 h3 h4 h5
  exact ⟨h1,h2,by linarith only [h3],h4,h5⟩

private lemma angle_ok (hd : Small g D d) {x y z r₁ r₂ r : ℝ}
    (hx : x ∈ g.left) (hy : y ∈ g.right) (hr : D.lo ≤ r) (he : r₁+r₂=r) (hz : r₁*x+r₂*y=r*z)
    (h : |r₁-r₂| ≤ 6*d) : z ∈ Ioo g.wide.lo g.wide.hi := by
  have hr' := D.pos.trans_le hr
  have hxy : |x-y| ≤ 2 := by
    obtain ⟨hx₁,hx₂⟩ := g.left_le hx
    obtain ⟨hy₁,hy₂⟩ := g.right_le hy
    grind [abs_le, g.all_lo, g.all_hi]
  have herr : |r * (2*z-(x+y))| ≤ 12*d := by
    have hId : r * (2*z-(x+y)) = (r₁-r₂)*(x-y) := by linear_combination (x+y)*he - 2*hz
    rw [hId, abs_mul, show 12*d = 6*d*2 by ring]
    exact mul_le_mul h hxy (abs_nonneg _) (le_trans (abs_nonneg _) h)
  rw [abs_mul, abs_of_pos hr'] at herr
  have hm := (mul_le_mul_of_nonneg_right hr (abs_nonneg _)).trans herr
  have lo := (abs_lt.mp ((mul_lt_mul_iff_right₀ D.pos).mp (hm.trans_lt hd.low))).1
  have hi := (abs_lt.mp ((mul_lt_mul_iff_right₀ D.pos).mp (hm.trans_lt hd.high))).2
  exact ⟨by linarith only [hx.1, hy.1, lo], by linarith only [hx.2, hy.2, hi]⟩

private structure Grid (g : Angle) (D : Band) (d t : ℝ) where
  small : Small g D d
  ht : 0 ≤ t
  C : ℝ
  pos : 0 < C
  large : t * D.hi ≤ C * d^2
  net : Finset ℝ
  subset : (net : Set ℝ) ⊆ Icc (D.lo/2) (D.hi/2)
  dense : ∀ r ∈ Icc (D.lo/2) (D.hi/2), ∃ j : net, |r-j.val| ≤ d

private lemma exists_grid (hd : Small g D d) (ht : 0 ≤ t) : Nonempty (Grid g D d t) := by
  obtain ⟨C,hC⟩ := exists_gt (max 0 (t*D.hi / d^2))
  obtain ⟨N,hN,hf,h⟩ := (isCompact_Icc (a := D.lo/2) (b := D.hi/2)).finite_cover_balls hd.pos
  obtain ⟨hp,hC⟩ := max_lt_iff.mp hC
  refine ⟨hd,ht,C,hp,(div_le_iff₀ (sq_pos_of_pos hd.pos)).mp hC.le,hf.toFinset,
    by simpa using hN, ?_⟩
  intro r hr
  obtain ⟨w,hw,hwr⟩ := mem_iUnion₂.mp (h hr)
  rw [Metric.mem_ball, Real.dist_eq] at hwr
  exact ⟨⟨w,hf.mem_toFinset.mpr hw⟩,hwr.le⟩

namespace Grid
variable (G : Grid g D d t)
private abbrev paid (j : G.net) : Prop := D.lo/2 ≤ j.val - 3*d ∧ j.val + 3*d ≤ D.hi/2
private lemma positive (j : G.net) : 0 < j.val := (half_pos D.pos).trans_le (G.subset j.prop).1
private def bonus (j : G.net) : ℝ :=
  if G.paid j then t * (j.val - 3*d) else 0
private lemma bonus_le (j : G.net) : G.bonus j ≤ t * D.hi := by
  unfold bonus
  split
  next h => exact mul_le_mul_of_nonneg_left (by linarith [h.2, G.small.pos, D.hi_pos]) G.ht
  exact mul_nonneg G.ht D.hi_pos.le

private abbrev mesh : Mesh where
  J := G.net
  ne := by
    obtain ⟨j,_⟩ := G.dense _ (left_mem_Icc.mpr (by linarith [D.lt]))
    exact ⟨j⟩
  h j := 2 * G.C * j.val
  s j := G.C * j.val^2
  e := G.bonus
  inj := fun _ _ he => Subtype.ext (mul_left_cancel₀ (mul_pos two_pos G.pos).ne' he)
  hpos j := mul_pos (mul_pos two_pos G.pos) (G.positive j)
  spos j := mul_pos G.pos (sq_pos_of_pos (G.positive j))
  enonneg j := by
    unfold bonus
    split
    next h => exact mul_nonneg G.ht ((half_pos D.pos).le.trans h.1)
    exact le_rfl
  ele j := by
    refine (G.bonus_le j).trans (G.large.trans (mul_le_mul_of_nonneg_left ?_ G.pos.le))
    exact pow_le_pow_left₀ G.small.pos.le
      ((show d ≤ D.lo/2 by linarith [G.small.dlo, G.small.pos]).trans (G.subset j.prop).1) _

private lemma challenge (j k : G.net) {r : ℝ} (hr : 0 ≤ r) :
    G.C * ((r-j.val)^2 - (r-k.val)^2) ≤ G.mesh.gap j r := by
  have h : 0 ≤ r * G.mesh.G r - (r * (2*G.C*k.val) - G.C * k.val^2) := G.mesh.gap_nonneg k hr
  change _ ≤ r * G.mesh.G r - (r * (2*G.C*j.val) - G.C * j.val^2)
  linear_combination h

private lemma closer (j : G.net) (hp : G.paid j) {r : ℝ} (h : 3*d ≤ |r - j.val|) :
    ∃ k : G.net, |r - k.val| + d ≤ |r - j.val| := by
  obtain ⟨hp₁,hp₂⟩ := hp
  have := G.small.pos
  obtain ⟨k,hk⟩ := G.dense (if j.val ≤ r then j.val + 2*d else j.val - 2*d) (by grind)
  grind

private lemma close (j : G.net) {r : ℝ} (hr : 0 ≤ r)
    (hp : G.paid j) (hg : G.mesh.gap j r < G.bonus j) : |r-j.val| < 3*d := by
  by_contra! h
  obtain ⟨k,hk⟩ := G.closer j hp h
  apply hg.not_ge
  refine (G.bonus_le j).trans (G.large.trans (le_trans ?_ (G.challenge j k hr)))
  apply mul_le_mul_of_nonneg_left _ G.pos.le
  have hh := pow_le_pow_left₀ (add_nonneg (abs_nonneg _) G.small.pos.le) hk 2
  rw [add_sq, sq_abs, sq_abs] at hh
  linarith only [hh, mul_nonneg (abs_nonneg (r-k.val)) G.small.pos.le]

private lemma fits : G.mesh.Fits g D t := by
  intro x hx y hy z r₁ r₂ r h₁ h₂ _ he hz j hb
  change _ < G.bonus j at hb
  have h₁' := G.mesh.gap_nonneg j h₁
  have h₂' := G.mesh.gap_nonneg j h₂
  have hp : G.paid j := by grind [bonus]
  have := G.close j h₁ hp ((le_add_of_nonneg_right h₂').trans_lt hb)
  have := G.close j h₂ hp ((le_add_of_nonneg_left h₁').trans_lt hb)
  have hr : r ∈ D := ⟨by grind, by grind⟩
  refine ⟨angle_ok G.small hx hy hr.1 he hz (by grind), hr, ?_⟩
  change 2 * G.bonus j ≤ r*t
  rw [bonus, ite_eq_left hp, mul_left_comm, mul_comm r]
  exact mul_le_mul_of_nonneg_left (by grind) G.ht

private lemma active {r : ℝ} (hr : r ∈ Icc (D.lo/2) (D.hi/2)) :
    ∃ j : G.net, G.mesh.G r = G.mesh.h j - G.mesh.s j/r ∧ |r-j.val| ≤ d := by
  have hrd : d < r := by linarith [hr.1, G.small.dlo, G.small.pos]
  have hr' := G.small.pos.trans hrd
  obtain ⟨k,hk⟩ := G.dense r hr
  let : Nonempty G.mesh.J := G.mesh.ne
  rcases roof_choice G.mesh.h G.mesh.s r with hz | ⟨j,hj⟩
  · have h := line_le_roof G.mesh.h G.mesh.s k r
    rw [hz, sub_nonpos, le_div_iff₀ hr'] at h
    have hh : k.val < 2*r := by grind
    exact False.elim ((not_lt_of_ge h) (by
      change G.C*k.val^2 < 2*G.C*k.val*r
      linear_combination mul_lt_mul_of_pos_left hh (mul_pos G.pos (G.positive k))))
  · refine ⟨j, hj, le_trans ?_ hk⟩
    have hh := G.challenge j k hr'.le
    rw [gap, Mesh.G, hj, mul_sub r, mul_div_cancel₀ _ hr'.ne', sub_self] at hh
    exact sq_le_sq.mp (sub_nonpos.mp (nonpos_of_mul_nonpos_right hh G.pos))

private lemma gain :
    Real.log ((D.hi/2 - 4*d)/(D.lo/2 + 4*d)) * (t * (1 - 8*d/D.lo)) ≤ G.mesh.gain := by
  let A : Band := ⟨_,_, by linarith [D.pos,G.small.pos], G.small.width⟩
  apply G.mesh.gain_ge A
  intro r hr
  obtain ⟨hlo,hhi⟩ : D.lo/2 + 4*d ≤ r ∧ r < D.hi/2 - 4*d := hr
  have := G.small.pos
  obtain ⟨j,hj,hclose⟩ := G.active (r:=r) (by grind)
  have hp : G.paid j := by grind
  refine ⟨j,hj,?_⟩
  change _ ≤ G.bonus j
  rw [bonus, ite_eq_left hp, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ G.ht
  have h : 4*d ≤ 8*d/D.lo*r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ D.pos]
    have hh := mul_le_mul_of_nonneg_left (show D.lo ≤ 2*r by linarith [G.small.pos]) G.small.pos.le
    linear_combination 4*hh
  grind
end Grid

/-- Mesh gains can approach logarithmic band length times target height. -/
public lemma exists_gain_gt (g : Angle) (D : Band) {t b : ℝ} (ht : 0 ≤ t) (hb : b < D.len * t) :
    ∃ M : Mesh, M.Fits g D t ∧ b < M.gain := by
  let f (d : ℝ) := Real.log ((D.hi/2 - 4*d)/(D.lo/2 + 4*d)) * (t * (1 - 8*d/D.lo))
  have hf : ContinuousAt f 0 := by
    have := D.pos
    have := D.hi_pos
    unfold f
    have h : (D.hi / 2 - 4 * 0) / (D.lo / 2 + 4 * 0) ≠ 0 := by
      rw [mul_zero, sub_zero, add_zero]; positivity
    fun_prop (disch := first | exact h | positivity)
  have h0 : f 0 = D.len * t := by
    simp [f, Band.len, div_div_div_cancel_right₀ (show (2:ℝ) ≠ 0 by norm_num)]
  obtain ⟨d,hd,h⟩ := ((eventually_small g D).and
    (hf.continuousWithinAt.eventually (lt_mem_nhds (hb.trans_eq h0.symm)))).exists
  obtain ⟨G⟩ := exists_grid hd ht
  exact ⟨G.mesh, G.fits, (show b < f d from h).trans_le G.gain⟩
end Mesh
end OAI.NumberTheory.Beal.Segre
end
end
