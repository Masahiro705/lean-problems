import Mathlib.NumberTheory.Pell
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace GaussSecond

private lemma parity {d : ℕ} {x y : ℤ}
    (h4 : d % 4 = 1 ∨ d % 4 = 2) (h : x^2 - (d:ℤ) * y^2 = 1) :
    x % 2 = 1 ∧ y % 2 = 0 := by
  have hm := Int.mul_emod (d:ℤ) (y^2) 4
  rw [Int.sq_emod_four] at hm
  have hx := Int.sq_emod_four x
  have hd : (d:ℤ) % 4 = 1 ∨ (d:ℤ) % 4 = 2 := by omega
  rcases hd with hd|hd <;> rw [hd] at hm <;> omega

private lemma split_square {a b m n z : ℕ}
    (hcp : a.Coprime b) (hm : m ∣ a) (hn : n ∣ b)
    (hpos : 0 < m*n) (h : a*b = (m*n)*z^2) :
    ∃ x y : ℕ, a = m*x^2 ∧ b = n*y^2 := by
  obtain ⟨s, hs⟩ := hm
  obtain ⟨t, ht⟩ := hn
  have hc : s.Coprime t := hcp.of_dvd (by rw [hs]; exact dvd_mul_left _ _)
    (by rw [ht]; exact dvd_mul_left _ _)
  have hg : IsUnit (gcd s t) := by rw [gcd_eq_nat_gcd, hc.gcd_eq_one]; exact isUnit_one
  have hsquare : s*t = z^2 := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [← h, hs, ht]
    ring
  obtain ⟨x, hx⟩ := exists_eq_pow_of_mul_eq_pow hg hsquare
  rw [gcd_comm] at hg
  rw [mul_comm] at hsquare
  obtain ⟨y, hy⟩ := exists_eq_pow_of_mul_eq_pow hg hsquare
  exact ⟨x,y,by rw [hs,hx],by rw [ht,hy]⟩

private lemma halves {d : ℕ} (hd : 0 < d) (h4 : d % 4 = 1 ∨ d % 4 = 2)
    (X Y : ℤ) (hx : 1 < X) (hy : 0 < Y)
    (h : X^2 - (d:ℤ)*Y^2 = 1)
    (hmin : ∀ x y : ℤ, 1 < x → x^2 - (d:ℤ)*y^2 = 1 → X ≤ x) :
    ∃ a b z : ℕ, a = b+1 ∧ a.Coprime b ∧ a*b = d*z^2 ∧ ¬ d ∣ b := by
  obtain ⟨hx2,hy2⟩ := parity h4 h
  let b := (X / 2).toNat
  let z := (Y / 2).toNat
  have hX : X = 2*(b:ℤ)+1 := by dsimp [b]; omega
  have hY : Y = 2*(z:ℤ) := by dsimp [z]; omega
  have hs : (b+1)*b = d*z^2 := by
    have h' : ((b:ℤ)+1)*b = (d:ℤ)*z^2 := by
      rw [hX, hY] at h
      linarith
    exact_mod_cast h'
  have hc : (b+1).Coprime b := by
    apply Nat.coprime_of_dvd'
    intro k _ h1 h2
    exact (Nat.dvd_add_iff_right h2).mpr h1
  refine ⟨b+1,b,z,rfl,hc,hs,?_⟩
  intro hb
  obtain ⟨u,v,hu,hv⟩ := split_square (m:=1) hc (one_dvd _) hb
    (by simpa using hd) (by simpa using hs)
  rw [one_mul] at hu
  have hu' : (b:ℤ)+1 = (u:ℤ)^2 := by exact_mod_cast hu
  have hv' : (b:ℤ) = (d:ℤ)*v^2 := by exact_mod_cast hv
  have h₁ : 1 < (u:ℤ) := by
    by_contra! hh
    have : (u:ℤ) = 0 ∨ (u:ℤ) = 1 := by omega
    rcases this with h₀|h₀ <;> rw [h₀] at hu' <;> norm_num at hu' <;> omega
  have hle := hmin u v h₁ (by linarith)
  nlinarith

private theorem split_fundamental {d : ℕ} (hd : 0 < d) (h4 : d % 4 = 1 ∨ d % 4 = 2)
    (hns : ¬ IsSquare d) :
    ∃ a b z : ℕ, a = b+1 ∧ a.Coprime b ∧ a*b = d*z^2 ∧ ¬ d ∣ b := by
  obtain ⟨s,hs⟩ := Pell.IsFundamental.exists_of_not_isSquare
    (Int.natCast_pos.mpr hd) (Int.isSquare_natCast_iff.not.mpr hns)
  refine halves hd h4 s.x s.y hs.1 hs.2.1 s.prop ?_
  intro x y hx hxy
  exact hs.x_le_x (a := Pell.Solution₁.mk x y hxy) hx

/-- The positive and negative principal forms for a prime determinant
congruent to one modulo four are properly equivalent.  Here we give the
integer solution of norm minus one giving that equivalence. -/
theorem negative_pell {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃ x y : ℤ, x^2 - (p : ℤ) * y^2 = -1 := by
  obtain ⟨a,b,z,h1,hc,hs,hb⟩ := split_fundamental hp.pos (.inl hp4) hp.prime.not_isSquare
  have ha : p ∣ a := (hp.dvd_mul.mp (show p ∣ a*b by rw [hs]; exact dvd_mul_right _ _)).resolve_right hb
  obtain ⟨y,x,hy,hx⟩ := split_square (n:=1) hc ha (one_dvd _) (by simpa using hp.pos)
    (z:=z) (by simpa using hs)
  rw [one_mul] at hx
  have h : p*y^2 = x^2+1 := by rw [← hx, ← hy, h1]
  exact ⟨x,y,by have hh : (p:ℤ)*y^2 = (x:ℤ)^2+1 := by exact_mod_cast h
                linarith⟩

private lemma diagonal_of_halves {m n a b z : ℕ}
    (hm : m ∣ a) (hn : n ∣ b) (hp : 0 < m*n) (h1 : a = b+1)
    (hc : a.Coprime b) (hs : a*b = m*n*z^2) :
    ∃ x y : ℤ, (m:ℤ)*x^2 - (n:ℤ)*y^2 = 1 := by
  obtain ⟨x,y,hx,hy⟩ := split_square hc hm hn hp hs
  have h : m*x^2 = n*y^2+1 := by rw [← hx, ← hy, h1]
  have hh : (m:ℤ)*x^2 = (n:ℤ)*y^2+1 := by exact_mod_cast h
  exact ⟨x,y,by linarith⟩

/-- Split the fundamental solution for the two discriminant types needed
below. The obstruction at p rules out the negative principal form. -/
theorem diagonal_pell_of_mod {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (h4 : p*q % 4 = 1 ∨ p*q % 4 = 2) (hneg : ¬ IsSquare (-1 : ZMod p)) :
    (∃ x y : ℤ, (p : ℤ)*x^2 - (q : ℤ)*y^2 = 1) ∨
    (∃ x y : ℤ, (q : ℤ)*x^2 - (p : ℤ)*y^2 = 1) := by
  have hcp := (Nat.coprime_primes hp hq).mpr hne
  have hpos := Nat.mul_pos hp.pos hq.pos
  have hns : ¬ IsSquare (p*q) := by
    rintro ⟨x, hx⟩
    have h : IsSquare p := by
      rw [isSquare_iff_exists_sq]
      apply exists_eq_pow_of_mul_eq_pow _ (hx.trans (pow_two _).symm)
      rw [gcd_eq_nat_gcd, hcp.gcd_eq_one]
      exact isUnit_one
    exact hp.prime.not_isSquare h
  obtain ⟨a,b,z,h1,hc,hs,hb⟩ := split_fundamental hpos h4 hns
  have hd : p*q ∣ a*b := by rw [hs]; exact dvd_mul_right _ _
  have h₁ := hp.dvd_mul.mp (dvd_trans (dvd_mul_right p q) hd)
  have h₂ := hq.dvd_mul.mp (dvd_trans (dvd_mul_left q p) hd)
  rcases h₁ with hpa | hpb <;> rcases h₂ with hqa | hqb
  · have ha := hcp.mul_dvd_of_dvd_of_dvd hpa hqa
    obtain ⟨x,y,hxy⟩ := diagonal_of_halves (n:=1) ha (one_dvd _) (by simpa using hpos)
      h1 hc (z:=z) (by simpa using hs)
    have e := congrArg (fun t : ℤ => (t : ZMod p)) hxy
    push_cast at e
    rw [ZMod.natCast_self, zero_mul, zero_mul, one_mul, zero_sub] at e
    exact absurd (show IsSquare (-1 : ZMod p) from
      ⟨y,by rw [← e, neg_neg, pow_two]⟩) hneg
  · exact .inl (diagonal_of_halves hpa hqb hpos h1 hc hs)
  · rw [Nat.mul_comm p q] at hs hpos
    exact .inr (diagonal_of_halves hqa hpb hpos h1 hc hs)
  · exact (hb (hcp.mul_dvd_of_dvd_of_dvd hpb hqb)).elim

/-- For the determinant pq where both primes are 3 mod 4, one of the
two diagonal forms with a single prime leading coefficient represents 1.
This is the nontrivial identification in the count of ambiguous classes. -/
theorem diagonal_pell {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp4 : p % 4 = 3) (hq4 : q % 4 = 3) (hneg : ¬ IsSquare (-1 : ZMod p)) :
    (∃ x y : ℤ, (p : ℤ)*x^2 - (q : ℤ)*y^2 = 1) ∨
    (∃ x y : ℤ, (q : ℤ)*x^2 - (p : ℤ)*y^2 = 1) := by
  exact diagonal_pell_of_mod hp hq hne (.inl (by rw [Nat.mul_mod, hp4, hq4])) hneg

end GaussSecond
