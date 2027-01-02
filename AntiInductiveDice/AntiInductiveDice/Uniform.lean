import AntiInductiveDice.Lattice

/-! Uniform polynomial envelopes. The filter restricts only t. The variables
x and u are free, including x arbitrarily large. -/
namespace AntiInductiveDice.Edge
open Filter Topology
noncomputable section

structure Pt where
  t : ℝ
  x : ℝ
  u : ℝ
  hu : u ∈ Set.Ico (0:ℝ) 1

def near := comap Pt.t (𝓝[>] 0)
def K (p : Pt) := 2+p.x^2
def T (p : Pt) := p.t^2

theorem tlim : Tendsto Pt.t near (𝓝[>] 0) := tendsto_comap
theorem smallT : ∀ᶠ p in near, 0 < p.t ∧ p.t ≤ 1 := by
  filter_upwards [tlim.eventually self_mem_nhdsWithin,
    (tlim.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one)] with p h h'
  exact ⟨h,h'.le⟩

/-- O(g) with an unspecified polynomial envelope in x. -/
def Bound (g f : Pt → ℝ) := ∃ k : ℕ, ∀ᶠ p in near, |f p| ≤ K p ^ k * g p
abbrev G := Bound (fun _ => 1)

variable {f g h j : Pt → ℝ}

theorem kg (p : Pt) : 2 ≤ K p := by unfold K; nlinarith [sq_nonneg p.x]

theorem Bound.of_le (h : ∀ᶠ p in near, |f p| ≤ g p) : Bound g f := by
  exact ⟨0,by simpa⟩

theorem Bound.mono (hf : Bound g f) (h₁ : ∀ᶠ p in near, |h p| ≤ |f p|) :
    Bound g h := by
  obtain ⟨k,hk⟩ := hf
  exact ⟨k,by filter_upwards [hk,h₁] with p hp he; exact he.trans hp⟩

theorem Bound.eq (hf : Bound g f) (h₁ : ∀ᶠ p in near, f p = h p) :
    Bound g h := hf.mono (by filter_upwards [h₁] with p hp; rw [hp])

theorem Bound.add (hf : Bound g f) (hh : Bound g h) :
    Bound g (fun p => f p + h p) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hh
  refine ⟨k+l+1,?_⟩
  filter_upwards [hk,hl] with p a b
  have hp : 1 ≤ K p := by linarith [kg p]
  have h0 : 0 < K p := by linarith
  have hg := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans a) (pow_pos h0 k)
  have e := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp (show k ≤ k+l by omega)) hg
  have e' := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp (show l ≤ k+l by omega)) hg
  rw [pow_succ]
  nlinarith only [abs_add_le (f p) (h p),a,b,e,e',
    mul_le_mul_of_nonneg_right (kg p) (show 0 ≤ K p^(k+l)*g p by positivity)]

theorem Bound.neg (hf : Bound g f) : Bound g (fun p => -f p) :=
  hf.mono (by simp)
theorem Bound.sub (hf : Bound g f) (hh : Bound g h) :
    Bound g (fun p => f p - h p) := by simpa only [sub_eq_add_neg] using hf.add hh.neg

theorem Bound.times (hf : Bound g f) (hh : G h) :
    Bound g (fun p => f p * h p) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hh
  refine ⟨k+l,?_⟩
  filter_upwards [hk,hl] with p a b
  rw [abs_mul,pow_add]
  simpa only [mul_one,mul_right_comm (K p^k) (g p)] using
    mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)

theorem Bound.left (hf : G f) (hh : Bound g h) :
    Bound g (fun p => f p * h p) := (hh.times hf).eq (by simp [mul_comm])

theorem Bound.power (hf : G f) (n : ℕ) : G (fun p => f p ^ n) := by
  induction n with
  | zero => apply Bound.of_le; simp
  | succ n ih => simpa only [pow_succ] using ih.times hf

theorem constG (c : ℝ) : G (fun _ => c) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt |c| (by norm_num : (1:ℝ) < 2)
  refine ⟨k,Eventually.of_forall fun p => ?_⟩
  rw [mul_one]
  exact hk.le.trans (pow_le_pow_left₀ (by norm_num) (kg p) k)

theorem xG : G (fun p => p.x^2) :=
  ⟨1,Eventually.of_forall fun p => by rw [pow_one,mul_one,abs_of_nonneg (sq_nonneg _)]; unfold K; linarith⟩

theorem uG : G Pt.u := Bound.of_le (Eventually.of_forall fun p => by
  rw [abs_of_nonneg p.hu.1]; exact p.hu.2.le)

theorem tG : G T := Bound.of_le (by
  filter_upwards [smallT] with p h
  rw [T,abs_of_nonneg (sq_nonneg _)]
  nlinarith [h.1,h.2])

structure Rate (e : Pt → ℝ) : Prop where
  small : ∀ᶠ p in near, e p ≤ 1
  lower : ∀ᶠ p in near, T p ^ 2 ≤ e p

variable {e : Pt → ℝ}
theorem Rate.four (he : Rate e) : Bound e (fun p => T p^2) :=
  Bound.of_le (by filter_upwards [he.lower] with p h; rwa [abs_of_nonneg (sq_nonneg _)])
theorem Rate.zero (he : Rate e) : Bound e (fun _ => 0) :=
  he.four.mono (by simp; exact Eventually.of_forall fun p => sq_nonneg _)

theorem Bound.grow (hf : Bound e f) (he : Rate e) : G f := by
  obtain ⟨k,hk⟩ := hf
  refine ⟨k,?_⟩
  filter_upwards [hk,he.small] with p a b
  exact a.trans (mul_le_mul_of_nonneg_left b (pow_nonneg (by linarith [kg p]) k))

structure Jet (e f a b : Pt → ℝ) : Prop where
  val : G a
  der : G b
  rem : Bound e (fun p => f p - (a p + T p*b p))

variable {a b c d : Pt → ℝ}
theorem Bound.jet (ha : G a) (he : Rate e) : Jet e a a (fun _ => 0) :=
  ⟨ha,constG 0,he.zero.eq (by simp)⟩

theorem Jet.grow (hf : Jet e f a b) (he : Rate e) : G f :=
  ((hf.rem.grow he).add (hf.val.add (tG.times hf.der))).eq (by simp)

theorem Jet.add (hf : Jet e f a b) (hh : Jet e h c d) :
    Jet e (fun p => f p + h p) (fun p => a p + c p) (fun p => b p + d p) :=
  ⟨hf.val.add hh.val,hf.der.add hh.der,(hf.rem.add hh.rem).eq
    (Eventually.of_forall fun p => by ring)⟩

theorem Jet.sub (hf : Jet e f a b) (hh : Jet e h c d) :
    Jet e (fun p => f p - h p) (fun p => a p - c p) (fun p => b p - d p) :=
  ⟨hf.val.sub hh.val,hf.der.sub hh.der,(hf.rem.sub hh.rem).eq
    (Eventually.of_forall fun p => by ring)⟩

theorem Jet.mul (hf : Jet e f a b) (hh : Jet e h c d) (he : Rate e) :
    Jet e (fun p => f p * h p) (fun p => a p * c p)
      (fun p => a p*d p + b p*c p) := by
  refine ⟨hf.val.times hh.val,(hf.val.times hh.der).add (hf.der.times hh.val),?_⟩
  exact (((hf.rem.times (hh.grow he)).add
    (hh.rem.times (hf.val.add (tG.times hf.der)))).add
    (he.four.times (hf.der.times hh.der))).eq (Eventually.of_forall fun p => by ring)

end
end AntiInductiveDice.Edge
