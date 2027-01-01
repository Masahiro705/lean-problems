# Gauss's fourth proof of quadratic reciprocity

This self-contained Lean project formalizes Gauss's *Summatio* §§32–33
via the exact signed quadratic Gauss sum.

For a finite set P of distinct odd primes, let N be their product and m
the number congruent to 3 modulo 4. Then

```text
∏ (p ∈ P) (N/p | p) = (-1)^(m(m-1)/2).
```

Here (a | p) is the Legendre symbol. For two primes this is the quadratic
reciprocity law.

- `GaussFourth/Phase.lean`: product evaluation and exact complex phase.
- `GaussFourth/Twist.lean`: square-fiber count and prime twist.
- `GaussFourth/CRT.lean`: explicit CRT substitution and twisted factorization.
- `GaussFourth/Product.lean`: arbitrary finite prime products, phase comparison,
  §32 and §33.
- [Appendix: previous Lean implementations and improvements](APPENDIX.md).

Build with Lean 4.37.1 and the locked Mathlib revision:

```sh
lake exe cache get $(awk '/^import Mathlib\./ {print $2}' GaussFourth/*.lean | sort -u)
lake build
bash audit.sh
```

The audit additionally requires `con-leche` available on PATH (the CI workflow
pins an independent version). See [the verification record](VERIFICATION.md) for measured results.
