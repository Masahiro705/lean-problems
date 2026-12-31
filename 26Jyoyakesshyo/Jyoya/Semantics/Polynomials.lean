import Jyoya.Problem6

/-!
# Problem 6. Pointwise identities and root multiplicities

Use coefficients to specify the degree and polynomial evaluation to state the
identity. Determine each root multiplicity by divisibility and sum over the
entire solution type. The quadratic example tests the effect of removing repeats.
-/

noncomputable section
namespace Jyoya.Audit6
open Polynomial Jyoya.Problem6
open scoped Classical

/-- Exact degree, spelled out without either degree function. -/
def Statement (n : ℕ) (p : ℂ[X]) : Prop :=
  p.coeff n ≠ 0 ∧ (∀ m, n < m → p.coeff m = 0) ∧
    ∀ x : ℂ, p.eval (x ^ 2 - 2) = p.eval x * p.eval (-x)

theorem by_evaluation {n : ℕ} (hn : 0 < n) (p : ℂ[X]) :
    IsSolution n p ↔ p.natDegree = n ∧
      ∀ x : ℂ, p.eval (x ^ 2 - 2) = p.eval x * p.eval (-x) := by
  rw [IsSolution, degree_eq_iff_natDegree_eq_of_pos hn]
  refine and_congr_right fun _ => ⟨fun h x => ?_, fun h => Polynomial.funext fun x => ?_⟩
  · simpa only [eval_comp, eval_mul, eval_neg, eval_X, eval_sub, eval_pow, eval_ofNat]
      using congrArg (eval x) h
  · simpa only [eval_comp, eval_mul, eval_neg, eval_X, eval_sub, eval_pow, eval_ofNat] using h x

theorem statement_iff {n : ℕ} (hn : 0 < n) (p : ℂ[X]) :
    Statement n p ↔ IsSolution n p := by
  rw [by_evaluation hn, Statement, ← and_assoc, ← natDegree_le_iff_coeff_eq_zero]
  refine and_congr_left fun _ => ⟨fun h => natDegree_eq_of_le_of_coeff_ne_zero h.2 h.1, ?_⟩
  intro h
  have h0 : p ≠ 0 := by
    rintro rfl
    exact hn.ne (by simpa using h)
  exact ⟨by rw [← h, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr h0, h.le⟩

/-- A root of multiplicity r appears exactly r times. -/
def Lists {n : ℕ} (p : ℂ[X]) (a : Fin n → ℂ) : Prop :=
  ∀ (z : ℂ) (k : ℕ), (X - C z) ^ k ∣ p ↔
    k ≤ (Finset.univ.filter fun i => z = a i).card

theorem lists_iff {n : ℕ} {p : ℂ[X]} (h0 : p ≠ 0) (a : Fin n → ℂ) :
    Lists p a ↔ p.roots = Finset.univ.val.map a := by
  rw [Lists, Multiset.ext]
  simp only [← le_rootMultiplicity_iff h0, count_roots]
  simp only [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map,
    Finset.card, Finset.filter_val, Function.comp_def]
  constructor
  · exact fun h z => le_antisymm ((h z _).mp le_rfl) ((h z _).mpr le_rfl)
  · intro h z k
    rw [h z]

theorem lists_zeros {n : ℕ} {p : ℂ[X]} {a : Fin n → ℂ} (h0 : p ≠ 0) (ha : Lists p a)
    (z : ℂ) : p.eval z = 0 ↔ ∃ i, a i = z := by
  rw [← IsRoot.def, ← mem_roots h0, (lists_iff h0 a).mp ha]
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]

abbrev Family (n : ℕ) := {p : ℂ[X] // Statement n p}

theorem nonzero {n : ℕ} (p : Family n) : p.val ≠ 0 := by
  intro h
  exact p.property.1 (by rw [h, coeff_zero])

theorem roots_exist {n : ℕ} (hn : 0 < n) (p : Family n) :
    ∃ a : Fin n → ℂ, Lists p.val a := by
  have hdeg := ((by_evaluation hn _).mp ((statement_iff hn _).mp p.property)).1
  have hlen : p.val.roots.toList.length = n := by
    rw [Multiset.length_toList, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, hdeg]
  have canonical (s : Multiset ℂ) (m : ℕ) (hm : s.toList.length = m) :
      ∃ a : Fin m → ℂ, s = Finset.univ.val.map a := by
    subst m
    exact ⟨s.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
  obtain ⟨a,ha⟩ := canonical _ _ hlen
  exact ⟨a,(lists_iff (nonzero p) a).mpr ha⟩

theorem family_finite {n : ℕ} (hn : 0 < n) : Finite (Family n) := by
  obtain ⟨T,hT,_⟩ := solution n hn
  let inst : Fintype (Family n) := Fintype.ofFinset (p := {p | Statement n p}) T
    fun p => (hT p).trans (statement_iff hn p).symm
  exact Finite.of_fintype _

/-- The total over the entire solution subtype is independent of the ordering
chosen separately for each polynomial. The type is finite and the listings exist. -/
theorem audit (n : ℕ) (hn : 0 < n) :
    letI : Finite (Family n) := family_finite hn
    letI := Fintype.ofFinite (Family n)
    Fintype.card (Family n) = 2 ^ n ∧
    (∃ a : Family n → Fin n → ℂ, ∀ p, Lists p.val (a p)) ∧
    ∀ a : Family n → Fin n → ℂ, (∀ p, Lists p.val (a p)) →
      ∑ p : Family n, ∑ i : Fin n, (a p i) ^ 2 = (4 * (n : ℂ) + 1) * 2 ^ (n - 1) := by
  let fin : Finite (Family n) := family_finite hn
  let inst := Fintype.ofFinite (Family n)
  obtain ⟨T,hT,ht,hs⟩ := solution n hn
  have hmem : ∀ p, p ∈ T ↔ Statement n p := fun p => (hT p).trans (statement_iff hn p).symm
  refine ⟨(Fintype.card_of_subtype T hmem).trans ht, Classical.axiomOfChoice (roots_exist hn), ?_⟩
  intro a ha
  rw [← hs, Finset.sum_subtype T hmem S]
  exact Finset.sum_congr rfl fun p _ =>
    (S_eq_sum ((lists_iff (nonzero p) _).mp (ha p))).symm

private def double (a : ℂ) : ℂ[X] := (X - C a)^2

private lemma double_roots (a : ℂ) : (double a).roots = {a,a} := by
  simp [double, roots_pow, two_smul]

/-- Each fixed point gives a quadratic solution with a repeated root. -/
private lemma double_solution {a : ℂ} (ha : a^2 - 2 = a) : IsSolution 2 (double a) := by
  rw [by_evaluation (by decide : 0 < 2)]
  refine ⟨by rw [double, natDegree_pow, natDegree_X_sub_C], ?_⟩
  intro x
  simp only [double, eval_pow, eval_sub, eval_X, eval_C]
  linear_combination (2*x^2 - 2 - a - a^2) * ha

/-- A repeated root already arises in degree two. -/
theorem repeated :
    let p : ℂ[X] := (X - C 2)^2
    Statement 2 p ∧ p.roots = {2,2} ∧ S p = 8 ∧ ∑ z ∈ p.roots.toFinset, z^2 = 4 := by
  have hp : IsSolution 2 (double 2) := double_solution (by norm_num)
  change Statement 2 (double 2) ∧ (double 2).roots = {2,2} ∧ S (double 2) = 8 ∧
    ∑ z ∈ (double 2).roots.toFinset, z^2 = 4
  refine ⟨(statement_iff (by decide) _).mpr hp, double_roots 2, ?_, ?_⟩ <;>
    norm_num [S, double_roots]

private lemma different : double 2 ≠ double (-1) := by
  intro h
  have e := congrArg (eval 2) h
  norm_num [double] at e

private theorem correction {p : ℂ[X]} (hp : IsSolution 2 p) :
    S p - ∑ z ∈ p.roots.toFinset, z^2 =
      (if p = double 2 then 4 else 0) + (if p = double (-1) then 1 else 0) := by
  by_cases h1 : p = double 2
  · subst p
    norm_num [S, double_roots, different]
  by_cases h2 : p = double (-1)
  · subst p
    norm_num [S, double_roots, h1]
  rw [if_neg h1, if_neg h2, add_zero, sub_eq_zero]
  obtain ⟨hc,hm⟩ := (polyEquiv 2 ⟨p,hp⟩).property
  rw [polyEquiv_val] at hc hm
  obtain ⟨a,b,hr⟩ := Multiset.card_eq_two.mp hc
  have hab : a ≠ b := by
    rintro rfl
    have hf : a^2 - 2 = a := by
      have hmem : f a ∈ p.roots.map f := Multiset.mem_map.mpr ⟨a,by simp [hr],rfl⟩
      rw [hm, hr] at hmem
      simpa [f] using hmem
    have he : (a - 2) * (a + 1) = 0 := by linear_combination hf
    have same (ha : IsSolution 2 (double a)) : p = double a := by
      have h : (⟨p,hp⟩ : {q // IsSolution 2 q}) = ⟨double a, ha⟩ := by
        apply (polyEquiv 2).injective
        apply Subtype.ext
        exact hr.trans (double_roots a).symm
      exact congrArg Subtype.val h
    rcases mul_eq_zero.mp he with h|h
    · have := sub_eq_zero.mp h
      subst a
      exact h1 (same (double_solution hf))
    · have ha : a = -1 := eq_neg_of_add_eq_zero_left h
      subst a
      exact h2 (same (double_solution hf))
  simp [S,hr,hab]

/-- Removing multiplicities changes even the aggregate over all polynomials. -/
theorem distinct_total (T : Finset ℂ[X]) (hT : ∀ p, p ∈ T ↔ Statement 2 p) :
    ∑ p ∈ T, S p = 18 ∧ ∑ p ∈ T, ∑ z ∈ p.roots.toFinset, z^2 = 13 := by
  have mem : ∀ p, p ∈ T ↔ IsSolution 2 p := fun p =>
    (hT p).trans (statement_iff (by decide) p)
  obtain ⟨U,hU,_,hs⟩ := solution 2 (by decide)
  have h : U = T := Finset.ext fun p => (hU p).trans (mem p).symm
  subst U
  norm_num at hs
  refine ⟨hs, ?_⟩
  have h1 := (mem (double 2)).mpr (double_solution (by norm_num))
  have h2 := (mem (double (-1))).mpr (double_solution (by norm_num))
  have hc := Finset.sum_congr (s₁ := T) rfl fun p hp => correction ((mem p).mp hp)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hs, Finset.sum_ite_eq',
      Finset.sum_ite_eq', if_pos h1, if_pos h2] at hc
  linear_combination -hc

end Jyoya.Audit6
