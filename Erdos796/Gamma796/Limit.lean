module

public import Gamma796.Checker
public import Gamma796.Upper

@[expose] public section

/-!
# Finite optimization of the variational constant

The maximum of the canonical scores through a fixed cutoff is attained,
and these maxima increase to Γ. A universal replacement of the last fibre
controls the loss even if a family has a very negative final excess.
The resulting error estimate does not use the prime number theorem.
-/

namespace Erdos796

open Filter Topology

private theorem score_succ (J : ℕ) (U : ℕ → Finset ℕ) :
    prefixScore (J+1) U =
      (∑ k ∈ Finset.range J, cofactorTerm U k) + excess U (J+1) / ((J : ℝ)+1) := by
  rw [prefixScore, Finset.sum_range_succ, cofactorTerm, cofactorWeight_eq_sub _ (by omega)]
  push_cast
  ring

private theorem head_eq_of_eq {J : ℕ} {U V : ℕ → Finset ℕ}
    (h : ∀ j ≤ J, U j = V j) :
    (∑ k ∈ Finset.range J, cofactorTerm U k) =
      ∑ k ∈ Finset.range J, cofactorTerm V k := by
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkj : k+1 ≤ J := Finset.mem_range.mp hk
  simp only [cofactorTerm, excess, excessInt, h _ hkj]

/-- The finite set of distinct scores at a fixed cutoff. -/
def finiteScores (J : ℕ) : Set ℝ :=
  {x | ∃ U, CompatiblePrefix J U ∧ prefixScore J U = x}

theorem finiteScores_nonempty (J : ℕ) : (finiteScores J).Nonempty :=
  ⟨_, primeFamily, compatible_compatiblePrefix primeFamily_compatible, rfl⟩

theorem finiteScores_finite (J : ℕ) : (finiteScores J).Finite := by
  let codes := Fin (J+1) → ↥((positiveIcc J).powerset)
  let decode : codes → ℕ → Finset ℕ :=
    fun c j => if hj : j ≤ J then (c ⟨j, Nat.lt_succ_of_le hj⟩).val else ∅
  apply (Set.finite_range fun c : codes => prefixScore J (decode c)).subset
  rintro _ ⟨U, hU, rfl⟩
  let c : codes := fun i => ⟨U i, Finset.mem_powerset.mpr (by
    intro x hx
    have hi := Nat.le_of_lt_succ i.isLt
    obtain ⟨h₁, h₂⟩ := mem_positiveIcc.mp (hU.1 i hi hx)
    exact mem_positiveIcc.mpr ⟨h₁, h₂.trans hi⟩)⟩
  have h : ∀ j ≤ J, decode c j = U j := by
    intro j hj
    simp [decode, c, hj]
  refine ⟨c, ?_⟩
  simp only [prefixScore, head_eq_of_eq h, excess, excessInt, h _ le_rfl]

/-- Exact maximum over compatible prefixes. No infinite family is optimized here. -/
noncomputable def finiteOptimum (J : ℕ) : ℝ := sSup (finiteScores J)

theorem finiteOptimum_attained (J : ℕ) :
    ∃ U, CompatiblePrefix J U ∧ prefixScore J U = finiteOptimum J :=
  (finiteScores_nonempty J).csSup_mem (finiteScores_finite J)

theorem prefixScore_le_finiteOptimum {J : ℕ} {U : ℕ → Finset ℕ}
    (h : CompatiblePrefix J U) : prefixScore J U ≤ finiteOptimum J :=
  le_csSup (finiteScores_finite J).bddAbove ⟨U, h, rfl⟩

private theorem score_extend {J : ℕ} {U : ℕ → Finset ℕ} (h : CompatiblePrefix J U) :
    prefixScore (J+1) (canonicalExtension J U) = prefixScore J U := by
  rw [score_succ, head_eq_of_eq (U := canonicalExtension J U) (V := U)
    (fun _ hj => canonicalExtension_of_le hj),
    excess_canonicalExtension (by omega) (h.1 J le_rfl)]
  rfl

theorem finiteOptimum_monotone : Monotone finiteOptimum := by
  apply monotone_nat_of_le_succ
  intro J
  obtain ⟨U, h, heq⟩ := finiteOptimum_attained J
  rw [← heq, ← score_extend h]
  exact prefixScore_le_finiteOptimum (compatible_compatiblePrefix
    (compatible_canonicalExtension h))

/-! ## A replacement compatible with *every* earlier fibre -/

/-- Keep 1 and just the primes exceeding the square root. -/
def resetFibre (n : ℕ) : Finset ℕ := insert 1 (newPrimes n.sqrt n)

private theorem reset_subset {n : ℕ} (hn : 0 < n) :
    resetFibre n ⊆ positiveIcc n := by
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact mem_positiveIcc.mpr ⟨le_rfl, hn⟩
  obtain ⟨_, hle, hp⟩ := mem_newPrimes.mp ha
  exact mem_positiveIcc.mpr ⟨hp.one_le, hle⟩

private theorem reset_card (n : ℕ) :
    (resetFibre n).card = Nat.primeCounting n - Nat.primeCounting n.sqrt + 1 := by
  rw [resetFibre, Finset.card_insert_of_notMem, card_newPrimes (Nat.sqrt_le_self n)]
  intro h
  exact Nat.not_prime_one (mem_newPrimes.mp h).2.2

private theorem rep_comm (A B : Finset ℕ) (m : ℕ) :
    productRepCount A B m ≤ productRepCount B A m := by
  apply Finset.card_le_card_of_injOn Prod.swap
  · intro x hx
    obtain ⟨h, hm⟩ := Finset.mem_filter.mp hx
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩,
      (Nat.mul_comm x.2 x.1).trans hm⟩
  · exact Prod.swap_injective.injOn

/-- If three large-prime-or-unit factors occur, two are distinct large
primes dividing the complementary factor of the third. -/
theorem resetFibre_compatible {n : ℕ} {A : Finset ℕ} (hA : A ⊆ positiveIcc n)
    (m : ℕ) : productRepCount (resetFibre n) A m ≤ 2 := by
  let R := ((resetFibre n) ×ˢ A).filter (fun z => z.1 * z.2 = m)
  have info : ∀ x ∈ R, x.1 ∈ resetFibre n ∧ (1 ≤ x.2 ∧ x.2 ≤ n) ∧
      x.1 * x.2 = m := by
    intro x hx
    obtain ⟨h, hm⟩ := Finset.mem_filter.mp hx
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp h
    exact ⟨ha, mem_positiveIcc.mp (hA hb), hm⟩
  have sep : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → x.1 ≠ y.1 := by
    intro x hx y hy hne he
    have hp : 0 < x.1 := by
      rcases Finset.mem_insert.mp (info x hx).1 with h | h
      · omega
      exact (mem_newPrimes.mp h).2.2.pos
    have hm := (info x hx).2.2.trans (info y hy).2.2.symm
    rw [← he] at hm
    exact hne (Prod.ext he (Nat.eq_of_mul_eq_mul_left hp hm))
  have large : ∀ x ∈ R, x.1 ≠ 1 → IsNewAt n.sqrt x.1 := by
    intro x hx hne
    obtain ⟨hlt, _, hp⟩ := mem_newPrimes.mp
      ((Finset.mem_insert.mp (info x hx).1).resolve_left hne)
    exact ⟨hlt, hp⟩
  have div : ∀ x ∈ R, ∀ y ∈ R, x.1 ≠ y.1 → IsNewAt n.sqrt y.1 → y.1 ∣ x.2 := by
    intro x hx y hy hne hp
    have hdiv : y.1 ∣ x.1 * x.2 := ⟨y.2, (info x hx).2.2.trans (info y hy).2.2.symm⟩
    apply (hp.2.dvd_or_dvd hdiv).resolve_left
    intro hd
    rcases Finset.mem_insert.mp (info x hx).1 with hone | hprime
    · exact (not_le_of_gt hp.2.one_lt) ((Nat.le_of_dvd
        (show 0 < x.1 by omega) hd).trans_eq hone)
    exact hne ((Nat.prime_dvd_prime_iff_eq hp.2
      (mem_newPrimes.mp hprime).2.2).mp hd).symm
  have clash : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, x.1 ≠ y.1 → x.1 ≠ z.1 →
      y.1 ≠ z.1 → y.1 ≠ 1 → z.1 ≠ 1 → False := by
    intro x hx y hy z hz hxy hxz hyz hy1 hz1
    have p := large y hy hy1
    have q := large z hz hz1
    have hd := ((Nat.coprime_primes p.2 q.2).mpr hyz).mul_dvd_of_dvd_of_dvd
      (div x hx y hy hxy p) (div x hx z hz hxz q)
    have hle := (Nat.le_of_dvd (info x hx).2.1.1 hd).trans (info x hx).2.1.2
    exact (not_le_of_gt (Nat.lt_succ_sqrt n)) ((Nat.mul_le_mul p.1 q.1).trans hle)
  change R.card ≤ 2
  by_contra! h
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card_iff.mp h
  have a := sep x hx y hy hxy
  have b := sep x hx z hz hxz
  have c := sep y hy z hz hyz
  by_cases h1 : y.1 = 1
  · exact clash y hy x hx z hz a.symm c b (by omega) (by omega)
  by_cases h2 : z.1 = 1
  · exact clash z hz x hx y hy b.symm c.symm a (by omega) h1
  exact clash x hx y hy z hz a b c h1 h2

private theorem append_compatible {J : ℕ} {U : ℕ → Finset ℕ}
    (h : CompatiblePrefix J U) {A : Finset ℕ} (ha : A ⊆ positiveIcc (J+1))
    (hs : ∀ m, productRepCount A A m ≤ 2)
    (hc : ∀ i ≤ J, ∀ m, productRepCount A (U i) m ≤ 2) :
    CompatiblePrefix (J+1) (fun i => if i ≤ J then U i else A) := by
  constructor
  · intro i hi
    dsimp only
    split_ifs with h1
    · exact h.1 i h1
    · rw [show i = J+1 by omega]
      exact ha
  · intro i hi j hj m
    dsimp only
    split_ifs with h1 h2
    · exact h.2 i h1 j h2 m
    · exact (rep_comm _ _ _).trans (hc i h1 m)
    · exact hc j (by omega) m
    · exact hs m

theorem prefix_le_finiteOptimum_add_reset {J : ℕ} {U : ℕ → Finset ℕ}
    (h : CompatiblePrefix J U) :
    (∑ k ∈ Finset.range J, cofactorTerm U k) ≤
      finiteOptimum (J+1) + Nat.primeCounting (J+1).sqrt / ((J : ℝ) + 1) := by
  let V := fun i => if i ≤ J then U i else resetFibre (J+1)
  have hv : CompatiblePrefix (J+1) V := by
    have hA := reset_subset (Nat.succ_pos J)
    apply append_compatible h hA (resetFibre_compatible hA)
    intro i hi
    apply resetFibre_compatible
    intro x hx
    obtain ⟨ha, hb⟩ := mem_positiveIcc.mp (h.1 i hi hx)
    exact mem_positiveIcc.mpr ⟨ha, by omega⟩
  have hx : excess V (J+1) = -(Nat.primeCounting (J+1).sqrt : ℝ) := by
    have hπ := Nat.monotone_primeCounting (Nat.sqrt_le_self (J+1))
    simp only [excess, excessInt, V, ite_eq_right (Nat.not_succ_le_self J), reset_card]
    push_cast [Nat.cast_sub hπ]
    ring
  have he := prefixScore_le_finiteOptimum hv
  rw [score_succ, head_eq_of_eq (U := V) (V := U) (fun i hi => ite_eq_left hi),
    hx, neg_div] at he
  linarith

/-- Explicit upper certificate with a square-root prime-counting penalty. -/
theorem Gamma_le_finiteOptimum_add_error {J : ℕ} (hJ : 0 < J) :
    Gamma ≤ finiteOptimum (J+1) + Nat.primeCounting (J+1).sqrt / ((J : ℝ) + 1)
      + gammaTailBound J :=
  Gamma_le_prefix_bound_add_tail hJ (fun _ h => prefix_le_finiteOptimum_add_reset h)

private theorem reset_loss_le {n : ℕ} (hn : 0 < n) :
    (Nat.primeCounting n.sqrt : ℝ) / n ≤ (n : ℝ) ^ (-(1/2 : ℝ)) := by
  have hle : Nat.primeCounting n.sqrt ≤ n.sqrt := by
    have hsub : Nat.primesLE n.sqrt ⊆ positiveIcc n.sqrt := by
      intro p hp
      have h := Nat.mem_primesLE.mp hp
      exact mem_positiveIcc.mpr ⟨h.2.one_le, h.1⟩
    simpa [positiveIcc] using Finset.card_le_card hsub
  have hs : (Nat.primeCounting n.sqrt : ℝ) ^ 2 ≤ (n : ℝ) := by
    exact_mod_cast (pow_le_pow_left₀ (Nat.zero_le _) hle 2).trans (Nat.sqrt_le' n)
  have h := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow] at h
  rw [show -(1/2 : ℝ) = 1/2 - 1 by norm_num, Real.rpow_sub_one (by positivity)]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem finiteOptimum_le_Gamma (J : ℕ) : finiteOptimum J ≤ Gamma := by
  obtain ⟨U,h,he⟩ := finiteOptimum_attained J
  rw [← he]
  exact prefixScore_le_Gamma h

/-- Explicit enclosure, with no prime counting required in its width. -/
theorem finiteOptimum_error {J : ℕ} (hJ : 0 < J) :
    Gamma - finiteOptimum (J+1) ≤ (J : ℝ) ^ (-(1/2 : ℝ)) + gammaTailBound J := by
  have h := reset_loss_le (Nat.succ_pos J)
  push_cast at h
  have h' := Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < J by positivity)
    (show (J : ℝ) ≤ (J : ℝ)+1 by linarith) (show -(1/2 : ℝ) ≤ 0 by norm_num)
  linarith [Gamma_le_finiteOptimum_add_error hJ]

theorem finiteOptimum_tendsto : Tendsto finiteOptimum atTop (𝓝 Gamma) := by
  have hpow : Tendsto (fun J : ℕ => (J : ℝ) ^ (-(1/2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/2 by norm_num)).comp
      tendsto_natCast_atTop_atTop
  have low : Tendsto (fun J : ℕ => Gamma - ((J : ℝ) ^ (-(1/2 : ℝ)) +
      gammaTailBound J)) atTop (𝓝 Gamma) := by
    simpa only [add_zero, sub_zero] using
      (tendsto_const_nhds (x := Gamma)).sub (hpow.add gammaTailBound_tendsto_zero)
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with J hJ
    change Gamma - _ ≤ finiteOptimum (J+1)
    linarith [finiteOptimum_error (J := J) hJ]
  · exact Eventually.of_forall fun J => finiteOptimum_le_Gamma (J+1)

theorem Gamma_eq_sup_finiteOptimum : Gamma = sSup (Set.range finiteOptimum) := by
  apply le_antisymm
  · apply le_of_tendsto finiteOptimum_tendsto
    have hb : BddAbove (Set.range finiteOptimum) := by
      refine ⟨Gamma, ?_⟩
      rintro _ ⟨J,rfl⟩
      exact finiteOptimum_le_Gamma J
    exact Eventually.of_forall fun J => le_csSup hb (Set.mem_range_self J)
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨J,rfl⟩
    exact finiteOptimum_le_Gamma J

/-! ## No finite canonical certificate attains the supremum -/

private def FreshSquare (J x : ℕ) : Prop :=
  ∃ p, IsNewAt J p ∧ x = p * p

private theorem fresh_disjoint {J x : ℕ} (h : IsOldAt J x ∨ IsNewAt J x) :
    ¬ FreshSquare J x := by
  rintro ⟨p, hp, rfl⟩
  have hlt : p < p*p := by simpa using Nat.mul_lt_mul_of_pos_left hp.2.one_lt hp.2.pos
  rcases h with h | h
  · exact (not_le_of_gt (hp.1.trans hlt)) h.2
  · exact (Nat.not_prime_of_dvd_of_lt (dvd_mul_right p p) hp.2.two_le hlt) h.2

/-- An enlarged fibre can use fresh prime squares, in which case it omits 1. -/
private structure Covered (J : ℕ) (A C : Finset ℕ) : Prop where
  base : ∀ x ∈ C, IsOldAt J x ∨ IsNewAt J x
  cover : ∀ x ∈ A, x ∈ C ∨ FreshSquare J x
  excluded : ∀ x ∈ A, FreshSquare J x → 1 ∉ A

private theorem Covered.factors {J p x : ℕ} {A C : Finset ℕ} (h : Covered J A C)
    (hp : IsNewAt J p) (hx : x ∈ A) (hd : p ∣ x) :
    x = p ∨ x = p * p := by
  rcases h.cover x hx with hb | ⟨q,hq,rfl⟩
  · rcases h.base x hb with ho | hn
    · exact (new_not_dvd_old hp ho hd).elim
    exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp.2 hn.2).mp hd).symm
  · have hq' := (Nat.prime_dvd_prime_iff_eq hp.2 hq.2).mp
      ((hp.2.dvd_or_dvd hd).elim id id)
    exact Or.inr (by rw [hq'])

/-- Any product representing a fresh square times b either uses that square
or is the diagonal p·p, the latter forcing b = 1. -/
private theorem square_rep {J p b x y : ℕ} {A B C D : Finset ℕ}
    (hA : Covered J A C) (hB : Covered J B D)
    (hp : IsNewAt J p) (hx : x ∈ A) (hy : y ∈ B)
    (he : x * y = p * p * b) :
    (x = p*p ∧ y = b) ∨ (x = b ∧ y = p*p) ∨ (b = 1 ∧ x = p ∧ y = p) := by
  have hpos := Nat.mul_pos hp.2.pos hp.2.pos
  by_cases ha : x = p*p
  · subst x
    exact Or.inl ⟨rfl, Nat.eq_of_mul_eq_mul_left hpos he⟩
  by_cases hb : y = p*p
  · subst y
    rw [Nat.mul_comm x] at he
    exact Or.inr (Or.inl ⟨Nat.eq_of_mul_eq_mul_left hpos he,rfl⟩)
  have hd : p ∣ x * y := ⟨p*b, he.trans (Nat.mul_assoc p p b)⟩
  have split : x = p ∧ y = p := by
    rcases hp.2.dvd_or_dvd hd with h | h
    · have heq := (hA.factors hp hx h).resolve_right ha
      rw [heq, Nat.mul_assoc p p b] at he
      exact ⟨heq, (hB.factors hp hy ⟨b, Nat.eq_of_mul_eq_mul_left hp.2.pos he⟩).resolve_right hb⟩
    · have heq := (hB.factors hp hy h).resolve_right hb
      rw [heq, Nat.mul_comm x, Nat.mul_assoc p p b] at he
      exact ⟨(hA.factors hp hx ⟨b, Nat.eq_of_mul_eq_mul_left hp.2.pos he⟩).resolve_right ha, heq⟩
  rw [split.1, split.2] at he
  exact Or.inr (Or.inr ⟨Nat.eq_of_mul_eq_mul_left hpos
    (he.symm.trans (Nat.mul_one _).symm),split⟩)

private theorem square_rep_count {J a b m : ℕ} {A B C D : Finset ℕ}
    (hA : Covered J A C) (hB : Covered J B D)
    (ha : a ∈ A) (hs : FreshSquare J a) (he : a * b = m) :
    productRepCount A B m ≤ 2 := by
  have ho := hA.excluded a ha hs
  rcases hs with ⟨p,hp,rfl⟩
  let other := if b = 1 then (p,p) else (b,p*p)
  apply le_trans _ (Finset.card_le_two (a := (p*p,b)) (b := other))
  apply Finset.card_le_card
  intro z hz
  obtain ⟨h, hm⟩ := Finset.mem_filter.mp hz
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp h
  rw [Finset.mem_insert, Finset.mem_singleton]
  rcases square_rep hA hB hp hx hy (hm.trans he.symm) with h | h | h
  · exact Or.inl (Prod.ext h.1 h.2)
  · have hb : b ≠ 1 := fun hb => ho ((h.1.trans hb) ▸ hx)
    rw [show other = (b,p*p) from ite_eq_right hb]
    exact Or.inr (Prod.ext h.1 h.2)
  · rw [show other = (p,p) from ite_eq_left h.1]
    exact Or.inr (Prod.ext h.2.1 h.2.2)

private theorem square_preserves {J m : ℕ} {A B C D : Finset ℕ}
    (hA : Covered J A C) (hB : Covered J B D)
    (h : productRepCount C D m ≤ 2) : productRepCount A B m ≤ 2 := by
  by_cases hleft : ∃ a ∈ A, FreshSquare J a ∧ ∃ b ∈ B, a*b = m
  · obtain ⟨a,ha,hs,b,_,he⟩ := hleft
    exact square_rep_count hA hB ha hs he
  by_cases hright : ∃ b ∈ B, FreshSquare J b ∧ ∃ a ∈ A, b*a = m
  · obtain ⟨b,hb,hs,a,_,he⟩ := hright
    exact (rep_comm _ _ m).trans (square_rep_count hB hA hb hs he)
  apply le_trans _ h
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hmem, hm⟩ := Finset.mem_filter.mp hz
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hmem
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨(hA.cover _ hx).resolve_right (fun hs => hleft ⟨_,hx,hs,_,hy,hm⟩),
     (hB.cover _ hy).resolve_right (fun hs => hright ⟨_,hy,hs,_,hx,(Nat.mul_comm _ _).trans hm⟩)⟩,
    hm⟩

private theorem score_extend_all {J K : ℕ} {U : ℕ → Finset ℕ} (h : CompatiblePrefix J U)
    (hk : J ≤ K) : prefixScore K (canonicalExtension J U) = prefixScore J U := by
  have hex : ∀ k, J ≤ k → excess (canonicalExtension J U) k = excess U J := by
    intro k hk
    rcases hk.eq_or_lt with rfl | hlt
    · simp [excess, excessInt]
    exact excess_canonicalExtension hlt (h.1 J le_rfl)
  induction K, hk using Nat.le_induction with
  | base =>
    rw [prefixScore, head_eq_of_eq (U := canonicalExtension J U) (V := U)
      (fun _ hj => canonicalExtension_of_le hj), hex J le_rfl]
    rfl
  | succ k hk ih =>
    rw [← ih, score_succ, prefixScore, hex (k+1) (by omega), hex k hk]

/-- After a canonical extension to q², insert p² and q² and remove 1 if present.
The resulting prefix is compatible and gains at least 1/q² in score. -/
theorem prefixScore_add_squares {J p q : ℕ} {U : ℕ → Finset ℕ}
    (h : CompatiblePrefix J U) (hp : IsNewAt J p) (hq : IsNewAt J q) (hlt : p < q) :
    ∃ V, CompatiblePrefix (q*q) V ∧
      prefixScore J U + 1 / ((q : ℝ) ^ 2) ≤ prefixScore (q*q) V := by
  let W := canonicalExtension J U
  have hw : Compatible W := compatible_canonicalExtension h
  have hbase : ∀ i, ∀ x ∈ W i, IsOldAt J x ∨ IsNewAt J x :=
    fun _ _ hx => mem_canonicalExtension_classify h hx
  have hcov : ∀ i, Covered J (W i) (W i) :=
    fun i => ⟨hbase i, fun _ hx => Or.inl hx, fun x hx hs => (fresh_disjoint (hbase i x hx) hs).elim⟩
  have hs : FreshSquare J (p*p) := ⟨p,hp,rfl⟩
  have ht : FreshSquare J (q*q) := ⟨q,hq,rfl⟩
  have hq1 : 1 < q*q := by simpa using Nat.mul_self_lt_mul_self_iff.mpr hq.2.one_lt
  have hp1 : 1 < p*p := by simpa using Nat.mul_self_lt_mul_self_iff.mpr hp.2.one_lt
  have hlt' := Nat.mul_self_lt_mul_self_iff.mpr hlt
  let A := insert (p*p) (insert (q*q) ((W (q*q)).erase 1))
  have hA : Covered J A (W (q*q)) := by
    refine ⟨hbase _, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Or.inr hs
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Or.inr ht
      exact Or.inl (Finset.mem_erase.mp hx).2
    · intro _ _ _
      simp [A, hp1.ne, hq1.ne]
  have hsub : A ⊆ positiveIcc (q*q) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact mem_positiveIcc.mpr ⟨hp1.le,hlt'.le⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact mem_positiveIcc.mpr ⟨hq1.le,le_rfl⟩
    exact hw.1 _ (Finset.mem_erase.mp hx).2
  have hcard : (W (q*q)).card + 1 ≤ A.card := by
    have hp0 : p*p ∉ W (q*q) := fun hx => fresh_disjoint (hbase _ _ hx) hs
    have hq0 : q*q ∉ W (q*q) := fun hx => fresh_disjoint (hbase _ _ hx) ht
    have he : (W (q*q)).card ≤ ((W (q*q)).erase 1).card + 1 := by
      by_cases he : 1 ∈ W (q*q)
      · exact (Finset.card_erase_add_one he).symm.le
      rw [Finset.erase_eq_of_notMem he]
      omega
    unfold A
    rw [Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem]
    · omega
    · simp [hq0]
    · simp [hlt'.ne, hp0]
  let k := q*q - 1
  have hk : k + 1 = q*q := by unfold k; omega
  let V := fun i => if i ≤ k then W i else A
  have hv : CompatiblePrefix (k+1) V := by
    rw [← hk] at hsub
    apply append_compatible (compatible_compatiblePrefix hw) hsub
    · exact fun m => square_preserves hA hA (hw.2 _ _ m)
    · exact fun i _ m => square_preserves hA (hcov i) (hw.2 _ _ m)
  have he : excess W (k+1) + 1 ≤ excess V (k+1) := by
    have he' : V (k+1) = A := ite_eq_right (Nat.not_succ_le_self k)
    simp only [excess, excessInt, he']
    rw [hk]
    push_cast
    have hc : ((W (q*q)).card : ℝ) + 1 ≤ A.card := by exact_mod_cast hcard
    linarith
  have hJ := hq.1.le.trans (Nat.le_mul_of_pos_right q hq.2.pos)
  have hden : (q : ℝ) ^ 2 = (k : ℝ) + 1 := by
    rw [pow_two]
    exact_mod_cast hk.symm
  refine ⟨V, hk ▸ hv, ?_⟩
  rw [← score_extend_all h hJ, ← hk, score_succ, score_succ, hden,
    head_eq_of_eq (U := V) (V := W) (fun _ hi => ite_eq_left hi)]
  rw [add_assoc, ← add_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right he (by positivity))

/-- The canonical finite optimum never attains Γ. This is a statement about
prime-only tails, not about arbitrary compatible infinite families. -/
theorem prefixScore_lt_Gamma {J : ℕ} {U : ℕ → Finset ℕ} (h : CompatiblePrefix J U) :
    prefixScore J U < Gamma := by
  obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes (J+1)
  obtain ⟨q,hq,hq'⟩ := Nat.exists_infinite_primes (p+1)
  obtain ⟨V,hV,hle⟩ := prefixScore_add_squares h (p := p) (q := q)
    ⟨hp,hp'⟩ ⟨by omega,hq'⟩ hq
  have hq0 := hq'.pos
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity))
    (hle.trans (prefixScore_le_Gamma hV))

theorem finiteOptimum_lt_Gamma (J : ℕ) : finiteOptimum J < Gamma := by
  obtain ⟨U,h,he⟩ := finiteOptimum_attained J
  rw [← he]
  exact prefixScore_lt_Gamma h

end Erdos796
