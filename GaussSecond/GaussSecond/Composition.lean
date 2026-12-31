import GaussSecond.Character

/-!
# Composition of the forms in a prime-power sequence

If two forms have the same middle coefficient and their leading coefficients
multiply to the leading coefficient of a third form of the same determinant,
the composition has a simple bilinear formula. For the sequence constructed
by `form_tower`, the common choice of root modulo the prime makes it possible
to arrange this situation by two integral shears.
-/

namespace GaussSecond

/-- Gauss's composition formula for concordant forms. All three determinants
are `b^2 - a*A*k`. The leading coefficients need not be relatively prime. -/
theorem compose (a b A k x y u v : ℤ) :
    evalForm a b (A*k) x y * evalForm A b (a*k) u v =
      evalForm (a*A) b k (x*u - k*y*v) (a*x*v + A*y*u + 2*b*y*v) := by
  unfold evalForm
  ring

/-- Compose the leading value of a form with a value of the principal
form, written with middle coefficient `b`. -/
theorem principal_action (a b c r y : ℤ) :
    evalForm a b c r (a*y) = a * ((r+b*y)^2 - (b^2-a*c)*y^2) := by
  have h := compose a b 1 c 1 0 r y
  simp only [one_mul, mul_one, zero_mul, mul_zero, add_zero, sub_zero] at h
  rw [← h]
  unfold evalForm
  ring

/-- If `B` is the chosen common middle coefficient, the difference of
squares shows that the shear parameter `(b-B)/q^i` is integral. -/
private theorem align {q : ℕ} (hq : q.Prime) {i : ℕ} {D b c B A k : ℤ}
    (hb : b^2 - (q:ℤ)^i * c = D) (hB : B^2 - (q:ℤ)^i * A * k = D)
    (hcop : ¬(q:ℤ) ∣ b + B) :
    ∃ s : ℤ, b = B + (q:ℤ)^i * s ∧
      ∀ x y : ℤ, evalForm ((q:ℤ)^i) b c x y = evalForm ((q:ℤ)^i) B (A*k) (x+s*y) y := by
  have hp := Nat.prime_iff_prime_int.mp hq
  have hdiv : (q:ℤ)^i ∣ b - B := by
    apply hp.pow_dvd_of_dvd_mul_left i hcop
    rw [← sq_sub_sq]
    exact ⟨c - A*k, by linear_combination hb - hB⟩
  obtain ⟨s, hs⟩ := hdiv
  have he : b = B + (q:ℤ)^i * s := by omega
  have hc : c = A*k + 2*B*s + (q:ℤ)^i*s^2 := by
    apply mul_left_cancel₀ (pow_ne_zero i hp.ne_zero)
    rw [he] at hb
    linear_combination hB - hb
  refine ⟨s,he,?_⟩
  intro x y
  rw [he,hc]
  unfold evalForm
  ring

/-- The product of values at levels i and j is represented at level i+j.
Both shears depend only on the levels. The resulting pair of coordinates
is bilinear in the two input pairs. -/
theorem tower_compose {q : ℕ} (hq : q.Prime) {D : ℤ} (b c : ℕ → ℤ)
    (det : ∀ n, b n ^ 2 - (q:ℤ)^n * c n = D) (cop : ∀ i j, ¬ (q:ℤ) ∣ b i + b j)
    (i j : ℕ) :
    ∃ s t : ℤ, b i = b (i+j) + (q:ℤ)^i * s ∧ b j = b (i+j) + (q:ℤ)^j * t ∧
      ∀ x y u v : ℤ,
        evalForm ((q:ℤ)^i) (b i) (c i) x y * evalForm ((q:ℤ)^j) (b j) (c j) u v =
          evalForm ((q:ℤ)^(i+j)) (b (i+j)) (c (i+j))
            ((x+s*y)*(u+t*v) - c (i+j)*y*v)
            ((q:ℤ)^i*(x+s*y)*v + (q:ℤ)^j*y*(u+t*v) + 2*b (i+j)*y*v) := by
  have h := det (i+j)
  rw [pow_add] at h
  obtain ⟨s, hs, hx⟩ := align hq (det i) h (cop i (i+j))
  rw [mul_comm ((q:ℤ)^i) ((q:ℤ)^j)] at h
  obtain ⟨t, ht, hu⟩ := align hq (det j) h (cop j (i+j))
  refine ⟨s, t, hs, ht, ?_⟩
  intro x y u v
  rw [hx, hu, compose, pow_add]

end GaussSecond
