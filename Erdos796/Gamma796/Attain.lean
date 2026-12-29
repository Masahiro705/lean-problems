module

public import Gamma796.Limit

@[expose] public section

/-!
# Attainment of the variational constant

Take one common ultrafilter limit of all coordinates of a maximizing sequence.
Every finite prefix of the limit occurs arbitrarily far along the sequence.
Only the upper tails are uniformly small. To rule out divergence to minus
infinity, bound partial sums of the nonnegative deficit from a summable
majorant before passing to the limit in the score.
-/

namespace Erdos796

open Filter Topology

/-- A family whose partial sums approach a lower bound up to the uniform
tail error has a summable score, and the score respects that lower bound. -/
theorem hasCofactorValue_of_prefix_lower {U : ℕ → Finset ℕ} (hU : Compatible U)
    {x : ℝ} (h : ∀ J : ℕ, 0 < J →
      x ≤ (∑ k ∈ Finset.range J, cofactorTerm U k) + gammaTailBound J) :
    HasCofactorValue U ∧ x ≤ cofactorValue U := by
  let M := weightedMajorant fullSidonMajorant
  have hs : Summable M := summable_weightedMajorant_full
  let d := fun k => M k - cofactorTerm U k
  have hd : ∀ k, 0 ≤ d k := fun k => sub_nonneg.mpr (cofactorTerm_le_weightedMajorant
    (compatible_excess_le_fullSidonMajorant U hU) k)
  have hsum : Summable d := by
    apply summable_of_sum_range_le (c := (∑' k, M k) - x) hd
    intro n
    have hlim : Tendsto
        (fun J => (∑ k ∈ Finset.range J, M k) + gammaTailBound J - x)
        atTop (𝓝 ((∑' k, M k) - x)) := by
      simpa only [add_zero] using
        (hs.tendsto_sum_tsum_nat.add gammaTailBound_tendsto_zero).sub_const x
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop n, eventually_ge_atTop 1] with J hJ hpos
    calc
      _ ≤ ∑ k ∈ Finset.range J, d k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hJ) (fun i _ _ => hd i)
      _ ≤ _ := by
        unfold d
        rw [Finset.sum_sub_distrib]
        linarith [h J hpos]
  have hval : Summable (cofactorTerm U) := by
    simpa only [d, sub_sub_cancel] using hs.sub hsum
  refine ⟨hval, ?_⟩
  have lim := hval.tendsto_sum_tsum_nat.add gammaTailBound_tendsto_zero
  rw [add_zero] at lim
  exact ge_of_tendsto lim ((eventually_ge_atTop 1).mono fun J hJ => h J hJ)

/-- Compactness with a one-sided bound on the limiting score. An exact copy
of any prescribed finite prefix occurs arbitrarily late in the sequence. -/
theorem compatible_limit_of_tendsto {W : ℕ → ℕ → Finset ℕ}
    (hw : ∀ n, Compatible (W n)) (hv : ∀ n, HasCofactorValue (W n))
    {x : ℝ} (hx : Tendsto (fun n => cofactorValue (W n)) atTop (𝓝 x)) :
    ∃ U, Compatible U ∧ HasCofactorValue U ∧ x ≤ cofactorValue U ∧
      ∀ J N : ℕ, ∃ n ≥ N, ∀ j ≤ J, W n j = U j := by
  let F := Ultrafilter.of (atTop : Filter ℕ)
  have hF : (F : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have pick (j : ℕ) : ∃ A ∈ (positiveIcc j).powerset, ∀ᶠ n in (F : Filter ℕ), W n j = A := by
    apply (Ultrafilter.eventually_exists_mem_iff (f := F)
      (P := fun A n => W n j = A) (positiveIcc j).powerset.finite_toSet).mp
    exact Eventually.of_forall fun n => ⟨W n j, Finset.mem_powerset.mpr ((hw n).1 j), rfl⟩
  choose U hsub hEq using pick
  have hu : Compatible U := by
    refine ⟨fun j => Finset.mem_powerset.mp (hsub j), ?_⟩
    intro i j m
    obtain ⟨n,hi,hj⟩ := ((hEq i).and (hEq j)).exists
    rw [← hi, ← hj]
    exact (hw n).2 i j m
  have stable (J : ℕ) : ∀ᶠ n in (F : Filter ℕ), ∀ j ≤ J, W n j = U j := by
    have he : ∀ᶠ n in (F : Filter ℕ), ∀ j ∈ Finset.range (J+1), W n j = U j :=
      (eventually_all_finset _).mpr (fun j _ => hEq j)
    exact he.mono fun n hn j hj => hn j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have low (J : ℕ) (hJ : 0 < J) :
      x ≤ (∑ k ∈ Finset.range J, cofactorTerm U k) + gammaTailBound J := by
    apply le_of_tendsto (hx.mono_left hF)
    filter_upwards [stable J] with n hn
    have same : (∑ k ∈ Finset.range J, cofactorTerm (W n) k) =
        ∑ k ∈ Finset.range J, cofactorTerm U k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k+1 ≤ J := Finset.mem_range.mp hk
      simp only [cofactorTerm, excess, excessInt, hn _ hk']
    rw [← same]
    exact cofactorValue_le_prefix_add_tail (hw n) (hv n) hJ
  obtain ⟨hval,hle⟩ := hasCofactorValue_of_prefix_lower hu low
  refine ⟨U, hu, hval, hle, ?_⟩
  intro J N
  exact (((eventually_ge_atTop N).filter_mono hF).and (stable J)).exists

/-- A maximizer whose every prefix is realized by arbitrarily long
finite optimizers. The realizing cutoff need not equal the prefix length. -/
theorem Gamma_attained_by_limit :
    ∃ U, Compatible U ∧ HasCofactorValue U ∧ cofactorValue U = Gamma ∧
      ∀ J N : ℕ, ∃ n ≥ N, J ≤ n ∧ ∃ V, CompatiblePrefix n V ∧
        prefixScore n V = finiteOptimum n ∧ ∀ j ≤ J, V j = U j := by
  choose V hV hopt using finiteOptimum_attained
  let W := fun n => canonicalExtension n (V n)
  have hw : ∀ n, Compatible (W n) := fun n => compatible_canonicalExtension (hV n)
  have hv : ∀ n, HasCofactorValue (W n) :=
    fun n => (prefixScore_hasSum (hV n)).summable
  have lim : Tendsto (fun n => cofactorValue (W n)) atTop (𝓝 Gamma) := by
    apply finiteOptimum_tendsto.congr
    exact fun n => ((prefixScore_hasSum (hV n)).tsum_eq.trans (hopt n)).symm
  obtain ⟨U,hu,hval,hle,hstable⟩ := compatible_limit_of_tendsto hw hv lim
  have he : cofactorValue U ≤ Gamma :=
    le_csSup gammaScores_bddAbove ⟨U,hu,hval,rfl⟩
  refine ⟨U,hu,hval,le_antisymm he hle,?_⟩
  intro J N
  obtain ⟨n,hn,hmatch⟩ := hstable J (max N J)
  obtain ⟨hN,hJ⟩ := max_le_iff.mp hn
  refine ⟨n,hN,hJ,V n,hV n,hopt n,?_⟩
  intro j hj
  rw [← hmatch j hj]
  exact (canonicalExtension_of_le (hj.trans hJ)).symm

/-- The supremum is a maximum over summable compatible infinite families. -/
theorem Gamma_attained :
    ∃ U, Compatible U ∧ HasCofactorValue U ∧ cofactorValue U = Gamma := by
  obtain ⟨U,hu,hval,he,_⟩ := Gamma_attained_by_limit
  exact ⟨U,hu,hval,he⟩

theorem Gamma_isGreatest : IsGreatest gammaScores Gamma :=
  ⟨Gamma_attained, fun _ h => le_csSup gammaScores_bddAbove h⟩

/-- Freezing the excess at any index gives a strict suboptimality certificate.
Thus a maximizing family must improve on each attained excess later on. -/
theorem maximizer_later_excess {U : ℕ → Finset ℕ} (hU : Compatible U)
    (hs : HasCofactorValue U) (he : cofactorValue U = Gamma) (J : ℕ) :
    ∃ j > J, excessInt U J < excessInt U j := by
  by_contra! h
  have hp : CompatiblePrefix J U := compatible_compatiblePrefix hU
  have hsum := prefixScore_hasSum hp
  apply (prefixScore_lt_Gamma hp).not_ge
  rw [← he, ← hsum.tsum_eq]
  apply Summable.tsum_le_tsum _ hs hsum.summable
  intro k
  unfold cofactorTerm
  apply mul_le_mul_of_nonneg_left _ (cofactorWeight_nonneg _)
  rcases le_or_gt (k+1) J with hle | hgt
  · simp only [excess, excessInt, canonicalExtension_of_le hle, le_refl]
  rw [excess_canonicalExtension hgt (hU.1 J)]
  unfold excess
  exact_mod_cast h (k+1) hgt

/-- The excess is unbounded on every tail of every maximizing family. -/
theorem maximizer_excess_unbounded {U : ℕ → Finset ℕ} (hU : Compatible U)
    (hs : HasCofactorValue U) (he : cofactorValue U = Gamma) (N : ℕ) (a : ℤ) :
    ∃ j ≥ N, a ≤ excessInt U j := by
  have grow (m : ℕ) : ∃ j ≥ N, excessInt U N + m ≤ excessInt U j := by
    induction m with
    | zero => exact ⟨N, le_rfl, by simp⟩
    | succ m ih =>
      obtain ⟨i,hi,hleft⟩ := ih
      obtain ⟨j,hj,hright⟩ := maximizer_later_excess hU hs he i
      exact ⟨j, hi.trans hj.le, by omega⟩
  obtain ⟨j,hj,hle⟩ := grow (a - excessInt U N).toNat
  exact ⟨j,hj,by omega⟩

/-- At each index a maximizer is at least as large as every available
subfamily of any other fibre that fits the index. -/
theorem maximizer_dominates {U : ℕ → Finset ℕ} (hU : Compatible U)
    (hs : HasCofactorValue U) (he : cofactorValue U = Gamma)
    {i j : ℕ} {A : Finset ℕ} (hi : A ⊆ U i) (hj : A ⊆ positiveIcc j) :
    A.card ≤ (U j).card := by
  by_contra! h
  have hj0 : 0 < j := by
    have := Finset.card_le_card hj
    simp [positiveIcc] at this
    omega
  let V := fun k => if k = j then A else U k
  have sub (k : ℕ) : ∃ l, V k ⊆ U l := by
    by_cases hk : k = j
    · exact ⟨i, by simpa only [V, ite_eq_left hk] using hi⟩
    exact ⟨k, by simp [V, hk]⟩
  have hv : Compatible V := by
    constructor
    · intro k
      by_cases hk : k = j
      · subst k
        simpa [V] using hj
      simpa [V, hk] using hU.1 k
    · intro k l m
      obtain ⟨a,ha⟩ := sub k
      obtain ⟨b,hb⟩ := sub l
      apply le_trans _ (hU.2 a b m)
      apply Finset.card_le_card
      intro z hz
      obtain ⟨hmem,hm⟩ := Finset.mem_filter.mp hz
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha hx, hb hy⟩, hm⟩
  have same (k : ℕ) (hk : k+1 ≠ j) : cofactorTerm U k = cofactorTerm V k := by
    simp only [cofactorTerm, excess, excessInt, V, ite_eq_right hk]
  have sv : Summable (cofactorTerm V) := by
    apply Summable.congr_atTop hs
    filter_upwards [eventually_ge_atTop j] with k hk
    exact same k (by omega)
  have better (k : ℕ) (hk : k+1 = j) : cofactorTerm U k < cofactorTerm V k := by
    rw [cofactorTerm, cofactorTerm, hk]
    apply mul_lt_mul_of_pos_left _ (by unfold cofactorWeight; positivity)
    unfold excess
    have h' : excessInt U j < excessInt V j := by
      simp only [excessInt, V, ite_eq_left rfl]
      omega
    exact_mod_cast h'
  have ht : cofactorValue U < cofactorValue V := by
    apply Summable.tsum_lt_tsum _ (better (j-1) (by omega)) hs sv
    intro k
    by_cases hk : k+1 = j
    · exact (better k hk).le
    exact (same k hk).le
  rw [he] at ht
  exact ht.not_ge (Gamma_isGreatest.2 ⟨V,hv,sv,rfl⟩)

/-- In particular the sizes form a nondecreasing staircase. -/
theorem maximizer_card_monotone {U : ℕ → Finset ℕ} (hU : Compatible U)
    (hs : HasCofactorValue U) (he : cofactorValue U = Gamma) :
    Monotone (fun j => (U j).card) := by
  intro i j hij
  apply maximizer_dominates hU hs he (i := i) (Finset.Subset.refl _)
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := mem_positiveIcc.mp (hU.1 i hx)
  exact mem_positiveIcc.mpr ⟨hx₁, hx₂.trans hij⟩

theorem maximizer_card_step {U : ℕ → Finset ℕ} (hU : Compatible U)
    (hs : HasCofactorValue U) (he : cofactorValue U = Gamma) (j : ℕ) :
    (U (j+1)).card ≤ (U j).card + 1 := by
  have h : (U (j+1)).erase (j+1) ⊆ positiveIcc j := by
    intro x hx
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hx
    obtain ⟨hx₁,hx₂⟩ := mem_positiveIcc.mp (hU.1 _ hm)
    exact mem_positiveIcc.mpr ⟨hx₁,by omega⟩
  have hb := maximizer_dominates hU hs he (Finset.erase_subset _ _) h
  by_cases hj : j+1 ∈ U (j+1)
  · have := Finset.card_erase_add_one hj
    omega
  rw [Finset.erase_eq_of_notMem hj] at hb
  omega

/-- Every nonnegative integer occurs as the excess of a maximizer. -/
theorem maximizer_excess_hits {U : ℕ → Finset ℕ} (hU : Compatible U)
    (hs : HasCofactorValue U) (he : cofactorValue U = Gamma) (m : ℕ) :
    ∃ j, excessInt U j = m := by
  have hex : ∃ j, (m : ℤ) ≤ excessInt U j := by
    obtain ⟨j,_,hj⟩ := maximizer_excess_unbounded hU hs he 0 m
    exact ⟨j,hj⟩
  have lo := Nat.find_spec hex
  refine ⟨Nat.find hex, ?_⟩
  cases ha : Nat.find hex with
  | zero =>
    rw [ha] at lo
    simp only [excessInt, compatible_zero_empty hU, Finset.card_empty] at lo
    omega
  | succ j =>
    have hb := Nat.find_min hex (show j < Nat.find hex by omega)
    rw [ha] at lo
    have := maximizer_card_step hU hs he j
    have hpi : Nat.primeCounting j ≤ Nat.primeCounting (j+1) :=
      Nat.monotone_primeCounting (Nat.le_succ j)
    unfold excessInt at hb lo ⊢
    omega

end Erdos796
