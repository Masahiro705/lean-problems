import FiniteCircle.Count

namespace FiniteCircle

theorem strict_iff_interval {m n k : ℤ} (hn : 0<n) :
    (- (2*m) < (2*n)*k ∧ (2*n)*k < 2*m) ↔
      -((m-1)/n) ≤ k ∧ k ≤ (m-1)/n := by
  have h₁ := @Int.le_ediv_iff_mul_le (-k) (m-1) n hn
  have h₂ := @Int.le_ediv_iff_mul_le k (m-1) n hn
  rw [show -((m-1)/n)≤k ↔ -k≤(m-1)/n by omega,h₁,h₂]
  ring_nf
  omega

theorem strict_code_card {m n : ℤ} (hm : 2≤m) (hn : 2≤n) :
    Nat.card {k : ℤ // -(2*m) < (2*n)*k ∧ (2*n)*k < 2*m} =
      (2*((m-1)/n)+1).toNat := by
  rw [Nat.subtype_card (Finset.Icc (-((m-1)/n)) ((m-1)/n)) (fun k => by
    rw [Finset.mem_Icc,strict_iff_interval (by omega : 0<n)])]
  rw [Int.card_Icc]
  congr 1
  ring

def evenSeedEquiv (n : ℤ) (hn : 0<n) :
    {a : Crown (2*n) // a.val%2=0} ≃ Fin n.toNat where
  toFun a := ⟨(a.val.val/2).toNat,by have := a.val.nonneg; have := a.val.lt_len; omega⟩
  invFun k := ⟨⟨2*(k.val:ℤ),by omega,by have := k.isLt; omega⟩,by change (2*(k.val:ℤ))%2=0; omega⟩
  left_inv := by
    intro a
    apply Subtype.ext
    apply Crown.ext'
    have := a.val.nonneg
    have := a.property
    change 2*(((a.val.val/2).toNat:ℕ):ℤ)=a.val.val
    omega
  right_inv := by
    intro k
    apply Fin.ext
    change (2*(k.val:ℤ)/2).toNat=k.val
    omega

theorem seed_card {n : ℤ} (hn : 0<n) : Nat.card {a : Crown (2*n) // a.val%2=0}=n.toNat := by
  rw [Nat.card_congr (evenSeedEquiv n hn),Nat.card_fin]

theorem sign_card (L B : ℤ) : Nat.card {s : Bool // B ∣ L} = if B ∣ L then 2 else 0 := by
  by_cases h : B ∣ L
  · rw [if_pos h]
    let e : {s : Bool // B ∣ L} ≃ Bool := ⟨Subtype.val,fun s => ⟨s,h⟩,fun _ => rfl,fun _ => rfl⟩
    rw [Nat.card_congr e]
    rw [Nat.card_eq_fintype_card,Fintype.card_bool]
  · rw [if_neg h]
    letI : IsEmpty {s : Bool // B ∣ L} := ⟨fun s => h s.property⟩
    exact Nat.card_of_isEmpty

theorem twice_dvd_twice (m n : ℤ) : 2*n ∣ 2*m ↔ n ∣ m := by
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k,by linarith⟩
  · rintro ⟨k,hk⟩
    exact ⟨k,by rw [hk]; ring⟩

/-- The number of homotopy classes: one per strict winding and two groups of
n isolated maps when n divides m. The integer parameter m,n is half the size. -/
theorem class_count (m n : ℤ) (hm : 2≤m) (hn : 2≤n) :
    Nat.card (Classes (Crown (2*m)) (Crown (2*n))) =
      (2*((m-1)/n)+1).toNat + (if n ∣ m then (2*n).toNat else 0) := by
  rw [← Nat.card_congr (classCodes (by omega : 0<2*m) (by omega : 4≤2*n) (by omega) (by omega))]
  let r := (m-1)/n
  letI : Fintype {k : ℤ // -(2*m)<(2*n)*k ∧ (2*n)*k<2*m} :=
    Fintype.ofFinset (p := {k : ℤ | -(2*m) < (2*n)*k ∧ (2*n)*k < 2*m}) (Finset.Icc (-r) r) (fun k => by simp only [Finset.mem_Icc,Set.mem_setOf_eq]; exact (strict_iff_interval (by omega : 0<n)).symm)
  rw [Nat.card_sum,Nat.card_prod,strict_code_card hm hn,sign_card,seed_card (by omega : 0<n)]
  by_cases h : n ∣ m
  · have h' := (twice_dvd_twice m n).mpr h
    simp only [if_pos h, if_pos h']; omega
  · have h' : ¬2*n ∣ 2*m := fun hh => h ((twice_dvd_twice m n).mp hh)
    simp [h,h']

theorem predecessor_quotient {m n : ℤ} (hm : 2≤m) (hn : 2≤n) :
    (m-1)/n = if n ∣ m then m/n-1 else m/n := by
  have hmod := Int.emod_nonneg m (by omega : n≠0)
  have hn' := Int.emod_lt_of_pos m (by omega : 0<n)
  have h := Int.emod_add_mul_ediv m n
  by_cases hd : n ∣ m
  · rw [if_pos hd]
    have hz := Int.emod_eq_zero_of_dvd hd
    rw [Int.ediv_eq_iff_of_pos (by omega : 0<n)]
    constructor <;> nlinarith
  · rw [if_neg hd]
    have hz : m%n≠0 := fun h => hd (Int.dvd_of_emod_eq_zero h)
    have hz' : 1≤m%n := by omega
    rw [Int.ediv_eq_iff_of_pos (by omega : 0<n)]
    constructor <;> nlinarith

theorem class_count_closed (m n : ℤ) (hm : 2≤m) (hn : 2≤n) :
    Nat.card (Classes (Crown (2*m)) (Crown (2*n))) =
      if n ∣ m then (2*(m/n)-1+2*n).toNat else (2*(m/n)+1).toNat := by
  rw [class_count m n hm hn,predecessor_quotient hm hn]
  have hn' : 0<n := by omega
  have hr : 0≤(m-1)/n := Int.ediv_nonneg (by omega) hn'.le
  by_cases h : n ∣ m
  · simp only [if_pos h] at *
    have he := predecessor_quotient hm hn
    rw [if_pos h] at he
    have hr' : 0≤m/n-1 := he ▸ hr
    omega
  · simp only [if_neg h,add_zero]

end FiniteCircle
