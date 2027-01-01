module
public import Gamma796.Exact
public import Erdos796.CollisionCleaning

@[expose] public section
namespace Erdos796.Envelope
open FiniteCertificate

abbrev Pool := Finset (Finset ℕ)

def trace (A : Finset ℕ) (j : ℕ) := A ∩ positiveIcc j

def ValidPool (J : ℕ) (K : Pool) : Prop :=
  (∀ A ∈ K, A ⊆ positiveIcc J) ∧
  ∀ A ∈ K, ∀ B ∈ K, Certificate.PairCompatible A B

instance (J : ℕ) (K : Pool) : Decidable (ValidPool J K) := by
  unfold ValidPool
  infer_instance

def choices (K : Pool) : Pool := insert ∅ K

theorem choices_nonempty (K : Pool) : (choices K).Nonempty := by
  exact ⟨∅, Finset.mem_insert_self _ _⟩

def profile (K : Pool) (j : ℕ) : ℕ :=
  (choices K).sup' (choices_nonempty K) (fun A => (trace A j).card)

theorem le_profile {K : Pool} {A : Finset ℕ} (hA : A ∈ K) (j : ℕ) :
    (trace A j).card ≤ profile K j :=
  Finset.le_sup' (fun A => (trace A j).card) (Finset.mem_insert_of_mem hA)

noncomputable def parent (K : Pool) (j : ℕ) : Finset ℕ :=
  Classical.choose (Finset.exists_mem_eq_sup' (choices_nonempty K) (fun A => (trace A j).card))

theorem parent_mem (K : Pool) (j : ℕ) : parent K j ∈ choices K :=
  (Classical.choose_spec (Finset.exists_mem_eq_sup' (choices_nonempty K) (fun A => (trace A j).card))).1

noncomputable def envelope (K : Pool) (j : ℕ) : Finset ℕ := trace (parent K j) j

theorem envelope_card (K : Pool) (j : ℕ) : (envelope K j).card = profile K j :=
  (Classical.choose_spec (Finset.exists_mem_eq_sup' (choices_nonempty K) (fun A => (trace A j).card))).2.symm

theorem parent_compat {J : ℕ} {K : Pool} (hK : ValidPool J K) (i j m : ℕ) :
    productRepCount (parent K i) (parent K j) m ≤ 2 := by
  have hi := parent_mem K i
  have hj := parent_mem K j
  rcases Finset.mem_insert.mp hi with hi | hi
  · simp [hi, productRepCount]
  rcases Finset.mem_insert.mp hj with hj | hj
  · simp [hj, productRepCount]
  exact (Certificate.pairCompatible_iff_all_products _ _).mp (hK.2 _ hi _ hj) m

theorem envelope_compatible {J : ℕ} {K : Pool} (hK : ValidPool J K) :
    CompatiblePrefix J (envelope K) := by
  constructor
  · intro j _
    exact Finset.inter_subset_right
  · intro i _ j _ m
    exact (CollisionCleaning.productRepCount_mono Finset.inter_subset_left Finset.inter_subset_left).trans
      (parent_compat hK i j m)

def familyPool (J : ℕ) (U : ℕ → Finset ℕ) : Pool :=
  (Finset.range (J+1)).image U

theorem familyPool_valid {J : ℕ} {U : ℕ → Finset ℕ} (hU : CompatiblePrefix J U) :
    ValidPool J (familyPool J U) := by
  constructor
  · intro A hA x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
    have hi' : i ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have h := mem_positiveIcc.mp (hU.1 i hi' hx)
    exact mem_positiveIcc.mpr ⟨h.1, h.2.trans hi'⟩
  · intro A hA B hB
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB
    apply (Certificate.pairCompatible_iff_all_products _ _).mpr
    exact hU.2 i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

theorem family_le_envelope {J : ℕ} {U : ℕ → Finset ℕ}
    (hU : CompatiblePrefix J U) {j : ℕ} (hj : j ≤ J) :
    (U j).card ≤ (envelope (familyPool J U) j).card := by
  rw [envelope_card]
  have hmem : U j ∈ familyPool J U := Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
  have h := le_profile hmem j
  simpa [trace, Finset.inter_eq_left.mpr (hU.1 j hj)] using h

theorem prefix_mono {J : ℕ} {U V : ℕ → Finset ℕ}
    (h : ∀ j ≤ J, (U j).card ≤ (V j).card) :
    prefixScore J U ≤ prefixScore J V := by
  have he (j : ℕ) (hj : j ≤ J) : excess U j ≤ excess V j := by
    have hc := h j hj
    simp only [excess, excessInt, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    exact sub_le_sub_right (sub_le_sub_right (by exact_mod_cast hc) _) _
  unfold prefixScore
  apply add_le_add
  · apply Finset.sum_le_sum
    intro k hk
    unfold cofactorTerm
    exact mul_le_mul_of_nonneg_left (he (k+1) (Finset.mem_range.mp hk)) (cofactorWeight_nonneg _)
  · exact div_le_div_of_nonneg_right (he J le_rfl) (by positivity)

def rationalExcess (K : Pool) (j : ℕ) : ℤ :=
  (profile K j : ℤ) - 1 - Nat.primeCounting j

def poolScore (J : ℕ) (K : Pool) : ℚ :=
  (∑ k ∈ Finset.range J, Certificate.cofactorWeight (k+1) * (rationalExcess K (k+1) : ℚ)) +
    (rationalExcess K J : ℚ) / ((J : ℚ) + 1)

theorem poolScore_eq (J : ℕ) (K : Pool) :
    poolScore J K = score J (envelope K) := by
  simp [poolScore, score, rationalExcess, excessInt, envelope_card]

theorem profile_mono {K L : Pool} (h : K ⊆ L) (j : ℕ) :
    profile K j ≤ profile L j := by
  apply Finset.sup'_le
  intro A hA
  exact Finset.le_sup' (fun A => (trace A j).card) (Finset.insert_subset_insert _ h hA)

theorem poolScore_mono (J : ℕ) {K L : Pool} (h : K ⊆ L) :
    poolScore J K ≤ poolScore J L := by
  rw [poolScore_eq, poolScore_eq]
  have hh := prefix_mono (J := J) (U := envelope K) (V := envelope L) (fun j _ => by
    simp only [envelope_card]
    exact profile_mono h j)
  rw [← cast_score, ← cast_score] at hh
  exact_mod_cast hh

/-- Every admissible continuation of the selected clique is bounded by
the envelope of the selected vertices and ALL remaining candidates,
even when those remaining candidates are not mutually compatible. -/
theorem completion_bound (J : ℕ) {K R C : Pool} (hC : C ⊆ K ∪ R) :
    poolScore J C ≤ poolScore J (K ∪ R) :=
  poolScore_mono J hC

def pools (J : ℕ) : Finset Pool :=
  ((positiveIcc J).powerset.powerset).filter (ValidPool J)

theorem pools_nonempty (J : ℕ) : (pools J).Nonempty := by
  refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
  simp [ValidPool]

def poolOptimum (J : ℕ) : ℚ :=
  (pools J).sup' (pools_nonempty J) (poolScore J)

theorem poolOptimum_eq (J : ℕ) : poolOptimum J = Enumeration.optimum J := by
  apply le_antisymm
  · obtain ⟨K, hK, hEq⟩ := Finset.exists_mem_eq_sup' (pools_nonempty J) (poolScore J)
    rw [poolOptimum, hEq, poolScore_eq]
    have h := prefixScore_le_finiteOptimum (envelope_compatible (Finset.mem_filter.mp hK).2)
    rw [← Enumeration.cast_optimum, ← cast_score] at h
    exact_mod_cast h
  · obtain ⟨U, hU, hEq⟩ := finiteOptimum_attained J
    let K := familyPool J U
    have hk := familyPool_valid hU
    have hm : K ∈ pools J := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (fun A hA => Finset.mem_powerset.mpr (hk.1 A hA)), hk⟩
    have h := prefix_mono (J := J) (U := U) (V := envelope K) (fun _ hj => family_le_envelope hU hj)
    rw [hEq, ← Enumeration.cast_optimum, ← cast_score, ← poolScore_eq] at h
    have h' : Enumeration.optimum J ≤ poolScore J K := by exact_mod_cast h
    exact h'.trans (Finset.le_sup' (poolScore J) hm)

/-- A prime above half the cutoff divides no other positive integer in the cutoff. -/
theorem isolated_dvd {J p x : ℕ} (hp : J < 2*p) (hx : x ∈ positiveIcc J)
    (hpx : p ∣ x) : x = p := by
  obtain ⟨d, hd⟩ := hpx
  obtain ⟨hx0, hxJ⟩ := mem_positiveIcc.mp hx
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, mul_zero] at hd
    omega
  by_cases h : d = 1
  · simpa [h] using hd
  have hd2 : 2 ≤ d := by omega
  have hh := Nat.mul_le_mul_left p hd2
  rw [← hd, mul_comm p 2] at hh
  omega

/-- Inserting such a prime in both compatible parents preserves all ordered
representation bounds. The other factor is forced, up to orientation. -/
theorem isolated_insert {J p : ℕ} {A B : Finset ℕ} (hp : p.Prime)
    (hpJ : p ≤ J) (hbig : J < 2*p)
    (hA : A ⊆ positiveIcc J) (hB : B ⊆ positiveIcc J)
    (h : ∀ m, productRepCount A B m ≤ 2) :
    ∀ m, productRepCount (insert p A) (insert p B) m ≤ 2 := by
  intro m
  let R := ((insert p A ×ˢ insert p B).filter fun z => z.1*z.2=m)
  change R.card ≤ 2
  have hpos : p ∈ positiveIcc J := mem_positiveIcc.mpr ⟨hp.pos, hpJ⟩
  have ha : insert p A ⊆ positiveIcc J := Finset.insert_subset_iff.mpr ⟨hpos,hA⟩
  have hb : insert p B ⊆ positiveIcc J := Finset.insert_subset_iff.mpr ⟨hpos,hB⟩
  by_cases hm : p ∣ m
  · have hs : R ⊆ {(p,m/p),(m/p,p)} := by
      intro z hz
      obtain ⟨hmz,hprod⟩ := Finset.mem_filter.mp hz
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hmz
      have hpz : p ∣ z.1*z.2 := by rw [hprod]; exact hm
      rcases hp.dvd_or_dvd hpz with hpx | hpy
      · have he := isolated_dvd hbig (ha hx) hpx
        have hf : z.2 = m/p := by rw [← hprod, he, Nat.mul_div_cancel_left _ hp.pos]
        simp [Finset.mem_insert, he, hf, Prod.ext_iff]
      · have he := isolated_dvd hbig (hb hy) hpy
        have hf : z.1 = m/p := by rw [← hprod, he, Nat.mul_div_cancel _ hp.pos]
        simp [Finset.mem_insert, he, hf, Prod.ext_iff]
    exact (Finset.card_le_card hs).trans Finset.card_le_two
  · have hs : R ⊆ (A ×ˢ B).filter (fun z => z.1*z.2=m) := by
      intro z hz
      obtain ⟨hmz,hprod⟩ := Finset.mem_filter.mp hz
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hmz
      have hn1 : z.1 ≠ p := by
        intro he
        exact hm ⟨z.2, by simpa [he] using hprod.symm⟩
      have hn2 : z.2 ≠ p := by
        intro he
        exact hm ⟨z.1, by simpa [he, Nat.mul_comm] using hprod.symm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(Finset.mem_insert.mp hx).resolve_left hn1,(Finset.mem_insert.mp hy).resolve_left hn2⟩,hprod⟩
    exact (Finset.card_le_card hs).trans (h m)

end Erdos796.Envelope
