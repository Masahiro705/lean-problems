# Appendix: previous Lean work, source provenance, and what changes here

The historical target is Gauss, *Summatio quarundam serierum singularium*,
[§§32–33](https://la.wikisource.org/wiki/Summatio_quarundam_serierum_singularium#32.):
§32 compares the phase for a product of arbitrary distinct odd primes; §33
specializes it to two. This project does not claim priority for reciprocity or
the signed Gauss-sum evaluation. The supplementary-law arguments in §§34–35 are
outside this project's scope.

## Direct predecessors and reusable formal mathematics

- [Google DeepMind, formal-papers, pinned GaussSum.lean](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/NumberTheory/LegendreSymbol/GaussSum.lean):
  already proves `IsPrimitiveRoot.sum_pow_sq_eq_prod_odd`,
  `IsPrimitiveRoot.sum_pow_sq_eq_prod_Icc`,
  `ZMod.quadGaussSum_one_of_odd_eq_I_pow`, `ZMod.quadGaussSum_prime` and provides
  `ZMod.crtCrossMap`, its bijectivity and its additive-character factorization.
  These are the key fourth-proof ingredients. In particular the exact complex
  phase is retained, rather than replaced by the square of a Gauss sum.
  `Phase.lean` adapts the product and exact evaluation sections; `CRT.lean`
  adapts the four CRT lemmas and supplies the twisted-square identity and
  two-factor sum factorization. Other discriminant, Jacobi and Kronecker
  evaluations from the original module are not copied. Source released under
  Apache 2.0 (license included); original naming preserved.
- [TauCeti, square-fiber count](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean#L57-L68),
  [quadratic twist](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/NumberTheory/LegendreSymbol/QuadraticChar/GaussSum.lean#L82-L116),
  and [Fin/ZMod equivalence](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Data/ZMod/FinEquiv.lean):
  adapt only the square-fiber proof `sum_comp_mul_sq` and finite representative
  sum bridge. The prime twist is proved directly by summing against the
  standard additive character, whose total sum is zero. Their general
  exponential-sum/character libraries are not runtime dependencies. Released
  under Apache 2.0; the Tau Ceti contributors retain credit.
- [Mathlib's existing reciprocity proof at the pinned revision](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/NumberTheory/LegendreSymbol/QuadraticReciprocity.lean):
  uses quadratic-character Gauss sums in a field of characteristic another
  prime and the Frobenius operation, notably `gaussSum_sq` and
  `MulChar.IsQuadratic.gaussSum_frob` and `Char.card_pow_card`. This is a distinct route from evaluating
  the signed complex exponential sum for an arbitrary odd integer. We use
  Mathlib's basic algebra, characters, trigonometry and finite sums, not its
  reciprocity theorem.
- [twonth/gauss-reciprocity](https://github.com/twonth/gauss-reciprocity/tree/cd1957c9dfc6bfebea305c73162205009081e143):
  formalizes Leep–Pollack's modern presentation of Gauss's *first* proof by
  prime induction and a three-candidate lift. This is not the fourth proof.
  No proof from that repository is imported.
- The sibling [GaussSecond](../GaussSecond/) formalizes different routes,
  including binary quadratic forms and ambiguous classes. No dependency
  on either sibling proof is introduced.

## Improvements and limits

The original exact evaluation is already a complete proof of its own
statement; replacing it is not our objective. The development here isolates
the smallest needed mathematical inputs from the external libraries and adds
the historical endpoint in terms of a finite set of primes. The CRT identity
explains why the local coefficient is the complementary modulus, not 1, and
the finite product theorem is generalized to an arbitrary integer coefficient.
Specializing that coefficient to 1 gives §32, whose parity computation and
positive square-root cancellation recover the integer sign. The two-prime
case is derived from this general result.

The repository dependency lock has only Mathlib and its normal dependencies.
The verification script traverses the kernel types and values of the actual
declarations, including private proofs and recursors, and independently
rejects imported reciprocal-law dependencies. It also requires that the
historical endpoint reaches the finite product, CRT, twist and exact signed
evaluation. Con-leche checks exported root proofs and their dependencies.
This makes the dependency argument explicit; it is not a claim that the
upstream Gauss-sum results are wrong or that no parallel formalization exists.

## Other proof routes (historical comparison)

[Hexagonmath 2612.07541v1](https://hexagonmath.org/2612.07541v1) is a
constructive, zero-import Eisenstein/Gauss-lemma argument for the reciprocal
law. We do not import it or reproduce that counting argument here. Its
axiomatic setting and implementation size are not directly comparable to
the Mathlib-based exact complex evaluation in this project.
