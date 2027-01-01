# Verification record

Local verification: January 1, 2027 (JST).

- Lean 4.37.1 release, Mathlib pinned at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.
- Full build: 6,959 jobs passed after narrowing the imports.
- Source-policy and root-coverage check: 39 public theorem roots; no
  `sorry`, admitted proof, extra axiom, or native evaluation escape.
- Lean typecheck and axiom report: all 39 roots; only `propext`,
  `Classical.choice`, `Quot.sound`.
- Imported module graph: 5,271 modules; no prior quadratic reciprocity,
  quadratic-character Gauss-sum reciprocity, Jacobi/Kronecker symbol proof module.
- Transitive value/type graph: 24,195 declarations; no forbidden earlier
  reciprocal-law endpoint or module. Seven separate proof-body paths checked.
- Independent checker: `con-leche` from Lean 4.38.0-rc2, pinned
  SHA-256 `ffc7a69740a5c2c53a9a580221adf0b5cb3ce405679e312a356e42f16492a621`.
  Named-root export includes all 39 roots. In verified mode, accepted
  23,331 declarations.

The values in the two graph counts differ because the independent checker
replays the Lean export, while the reachability audit separately traverses
kernel declarations, types and generated recursor structures.

## Historical body-only dependency paths

```text
GaussFourth.section33 → GaussFourth.section32
GaussFourth.section33 → GaussFourth.section32 → GaussFourth.section32_half
GaussFourth.section33 → GaussFourth.section32 → GaussFourth.section32_half → GaussFourth.factor_at_one → GaussFourth.crt_product
GaussFourth.section33 → GaussFourth.section32 → GaussFourth.section32_half → GaussFourth.factor_at_one → GaussFourth.crt_product → ZMod.quadGaussSum_mul_coprime
GaussFourth.section33 → GaussFourth.section32 → GaussFourth.section32_half → ZMod.quadGaussSum_one_of_odd_eq_I_pow
GaussFourth.section33 → GaussFourth.section32 → GaussFourth.section32_half → ZMod.quadGaussSum_one_of_odd_eq_I_pow → IsPrimitiveRoot.sum_pow_sq_eq_prod_Icc → IsPrimitiveRoot.sum_pow_sq_eq_prod_odd
GaussFourth.section33 → GaussFourth.section32 → GaussFourth.section32_half → GaussFourth.factor_at_one → GaussFourth.prime_evaluation → GaussFourth.prime_twist
```

The main theorem statements are independently mirrored in Audit.lean.
The exact original example N=1155 is also kernel-checked via direct square
witnesses and exhaustive exclusion in Z/11Z. The dedicated
[workflow](../.github/workflows/gauss-fourth.yml) reproduces the checks.
