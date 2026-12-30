import FLT
import FLT.Optimality

#check (fermatLastTheorem : FermatLastTheorem)
example : ∀ n : ℕ, 3 ≤ n → ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x^n + y^n ≠ z^n :=
  fun n hn x y z hx hy hz => fermatLastTheorem n hn x y z hx.ne' hy.ne' hz.ne'

#print axioms OAI.NumberTheory.Beal.noCrossing
#print axioms OAI.NumberTheory.Beal.Cyclic.Fiber.fermat_bound
#print axioms OAI.NumberTheory.Beal.Cyclic.Fiber.fermat_bound_seven
#print axioms ATGFLT.parityBound
#print axioms OAI.NumberTheory.Beal.Cyclic.Fiber.fermat_bound_even_sharp
#print axioms OAI.NumberTheory.Beal.Cyclic.Fiber.optimal_bits
#print axioms ATGFLT.closeLarge
#print axioms ATGFLT.no_small_fifth
#print axioms fermatLastTheorem
