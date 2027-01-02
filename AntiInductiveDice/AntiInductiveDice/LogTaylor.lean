import AntiInductiveDice.MomentsTaylor
namespace AntiInductiveDice.Edge
open Filter Topology Asymptotics
noncomputable section

private theorem logRem {z : ℝ → ℂ} (hz : z =O[𝓝[>] 0] (fun t => t^2)) :
    ∃ w : ℝ → ℂ, ContinuousWithinAt w (Set.Ioi 0) 0 ∧ w 0 = 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), Complex.log (1+z t) =
       z t - z t^2/2 + z t^3/3 + w t*(t:ℂ)^7 := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hz0 : Tendsto z (𝓝[>] 0) (𝓝 0) := hz.trans_tendsto (by simpa using ht.pow 2)
  have h1 := (Complex.log_sub_logTaylor_isBigO 3).comp_tendsto hz0
  have h2 : (fun t => (z t)^4) =O[𝓝[>] 0] fun t => t^8 := by
    simpa only [← pow_mul] using hz.pow 4
  have h3 := (h1.trans h2).trans_isLittleO
    ((isLittleO_pow_pow (𝕜 := ℝ) (by decide : 7 < 8)).mono nhdsWithin_le_nhds)
  let q := fun t => Complex.log (1+z t) - Complex.logTaylor 4 (z t)
  have h4 : q =o[𝓝[>] 0] (fun t => (t:ℂ)^7) := by
    apply IsLittleO.of_bound
    intro c hc
    simpa [Function.comp_def,q,norm_pow,Complex.norm_real] using h3.def hc
  let w := fun t : ℝ => q t / (t:ℂ)^7
  have hw : w 0 = 0 := by simp [w]
  refine ⟨w,?_,hw,?_⟩
  · unfold ContinuousWithinAt; rw [hw]; exact h4.tendsto_div_nhds_zero
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast (show 0 < t from ht).ne'
  unfold w q
  rw [div_mul_cancel₀ _ (pow_ne_zero _ ht')]
  norm_num [Complex.logTaylor,Finset.sum_range_succ]
  ring


private theorem cubic_parts (z w : ℂ) (t A B : ℝ)
    (hr : z.re = t^2*A) (hi : z.im = t^3*B) :
    let q := z - z^2/2 + z^3/3 + w*(t:ℂ)^7
    q.re = t^2*(A - t^2*A^2/2 + t^4*(B^2/2 + A^3/3 - t^2*A*B^2 + t*w.re)) ∧
    q.im = t^3*(B - t^2*A*B + t^4*(A^2*B - t^2*B^3/3 + w.im)) := by
  dsimp only
  rw [← Complex.ofReal_pow,show z^3 = z*z*z by ring,sq z]
  norm_num [Complex.mul_re,Complex.mul_im,hr,hi,← Complex.ofReal_pow]
  constructor <;> ring

set_option maxHeartbeats 1200000 in
theorem Expansion.log {ψ : ℝ → ℂ} {c : Coeff} {k : ℕ} (hk : k ≤ 2)
    (h : Expansion (fun t => ψ t-1) c k) :
    Expansion (fun t => Complex.log (ψ t)) c.cumulant k := by
  obtain ⟨U,V,hU,hV,hzero,hz⟩ := h
  let A := fun t : ℝ => c.r + t^2*c.d + t^(2*k)*U t
  let B := fun t : ℝ => c.a + t^2*c.b + t^(2*k)*V t
  have ha : ContinuousWithinAt A (Set.Ioi 0) 0 := by unfold A; fun_prop
  have hb : ContinuousWithinAt B (Set.Ioi 0) 0 := by unfold B; fun_prop
  let z := fun t => ψ t-1
  have ho : z =O[𝓝[>] 0] (fun t => t^2) := by
    let m := fun t : ℝ => (A t:ℂ) + (t:ℂ)*B t*Complex.I
    have hc : ContinuousWithinAt m (Set.Ioi 0) 0 := by unfold m; fun_prop
    have hh : (fun t : ℝ => (t:ℂ)^2) =O[𝓝[>] 0] (fun t => t^2) := by
      exact isBigO_of_le _ (fun t => by simp [norm_pow,Complex.norm_real])
    have h' := (hc.isBigO_one ℝ).mul hh
    simp only [one_mul] at h'
    refine h'.congr' ?_ EventuallyEq.rfl
    filter_upwards [hz] with t h
    rw [← Complex.ofReal_pow]
    apply Complex.ext <;> simp only [m,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,z,h.1,h.2,A,B] <;> ring
  obtain ⟨w,hw,hw0,hw'⟩ := logRem ho
  let s := fun t : ℝ => t^(4-2*k)
  let U' := fun t => U t - (s t*c.d+t^2*U t)*(A t+c.r)/2 +
      s t*((B t)^2/2+(A t)^3/3-t^2*A t*(B t)^2+t*(w t).re)
  let V' := fun t => V t - (s t*c.d+t^2*U t)*B t - c.r*(s t*c.b+t^2*V t) +
      s t*((A t)^2*B t-t^2*(B t)^3/3+(w t).im)
  have hrw : ContinuousWithinAt (fun t => (w t).re) (Set.Ioi 0) 0 :=
    Complex.continuous_re.continuousAt.comp_continuousWithinAt hw
  have hiw : ContinuousWithinAt (fun t => (w t).im) (Set.Ioi 0) 0 :=
    Complex.continuous_im.continuousAt.comp_continuousWithinAt hw
  have hsc : ContinuousWithinAt s (Set.Ioi 0) 0 := by unfold s; fun_prop
  refine ⟨U',V',?_,?_,?_,?_⟩
  · unfold U'
    exact (hU.sub (((hsc.mul_const _).add ((continuousWithinAt_id.pow 2).mul hU)).mul
      (ha.add_const _ ) |>.div_const _)).add (hsc.mul
        (((((hb.pow 2).div_const _).add ((ha.pow 3).div_const _)).sub
          (((continuousWithinAt_id.pow 2).mul ha).mul (hb.pow 2))).add (continuousWithinAt_id.mul hrw)))
  · unfold V'
    exact ((hV.sub (((hsc.mul_const _).add ((continuousWithinAt_id.pow 2).mul hU)).mul hb)).sub
      (((hsc.mul_const _).add ((continuousWithinAt_id.pow 2).mul hV)).const_mul _)).add
        (hsc.mul ((((ha.pow 2).mul hb).sub (((continuousWithinAt_id.pow 2).mul (hb.pow 3)).div_const _)).add hiw))
  · rcases hzero with h|h
    · exact Or.inl h
    by_cases he : k = 2
    · exact Or.inl he
    have hne : 4-2*k ≠ 0 := by omega
    right
    simp [U',V',s,zero_pow hne,h.1,h.2]
  filter_upwards [hz,hw'] with t ht he
  have hp := cubic_parts (z t) (w t) t (A t) (B t) ht.1 ht.2
  rw [show 1+z t = ψ t by unfold z; ring] at he
  rw [he,hp.1,hp.2]
  have hs : t^(2*k)*s t = t^4 := by
    unfold s; rw [← pow_add,show 2*k+(4-2*k)=4 by omega]
  simp only [Coeff.cumulant,U',V']
  have h1 : A t - c.r - (t^2*c.d+t^(2*k)*U t) = 0 := by unfold A; ring
  have h2 : B t - c.a - (t^2*c.b+t^(2*k)*V t) = 0 := by unfold B; ring
  constructor
  · linear_combination -(t^2)*((B t)^2/2+(A t)^3/3-t^2*A t*(B t)^2+t*(w t).re -
      c.d*(A t+c.r)/2)*hs + (t^2-t^4*(A t+c.r)/2)*h1
  · linear_combination -(t^3)*((A t)^2*B t-t^2*(B t)^3/3+(w t).im-c.d*B t-c.r*c.b)*hs -
      (t^5*B t)*h1 + (t^3-c.r*t^5)*h2

end
end AntiInductiveDice.Edge
