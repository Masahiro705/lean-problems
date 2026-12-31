# Gauss’s second proof of quadratic reciprocity

[![GaussSecond](https://github.com/Masahiro705/lean-problems/actions/workflows/gauss-second.yml/badge.svg?branch=main)](https://github.com/Masahiro705/lean-problems/actions/workflows/gauss-second.yml)

[Statement](../PROBLEM.md#gausssecond) · [Verification record](VERIFICATION.md) · [First edition, arts. 260–262](https://www.e-rara.ch/download/pdf/1706930.pdf#page=50)

Two Lean proofs follow Gauss’s second proof at different levels of generality. Both prove the same statement for distinct odd primes $p,q$.

$$
\left(\frac{p}{q}\right)\left(\frac{q}{p}\right)=(-1)^{\lfloor p/2\rfloor\lfloor q/2\rfloor}.
$$

The formal hypotheses are just `[Fact p.Prime] [Fact q.Prime]`, `p ≠ 2`, `q ≠ 2` and `p ≠ q`. The modulus is the first argument of `legendreSym`. The signed formulation, an implication for composite moduli and all three supplements are also proved.

| Approach | Lean import | Main theorem | Notes | Type checks |
|---|---|---|---|---|
| Proper class group, arts. 258–262 | `GaussSecond.Classical` | [`GaussSecond.ClassicalProof.quadratic_reciprocity`](GaussSecond/Classical/Law.lean) | [日本語](CLASSICAL-JA.md) | [AuditClassical](AuditClassical.lean) |
| Prime-power descent, art. 262 | `GaussSecond` | [`GaussSecond.quadratic_reciprocity`](GaussSecond/Reciprocity.lean) | [日本語](RESEARCH.md) | [Audit](Audit.lean) |

## Proper class group

Take $D=b^2-ac$ nonsquare and $\gcd(a,2b,c)=1$. For $D<0$ take positive definite forms. No squarefreeness assumption is needed. The ordinary discriminant is $4D$.

1. [Classes](GaussSecond/Classical/Classes.lean) takes the quotient under integral substitutions of determinant one. [Group](GaussSecond/Classical/Group.lean) constructs composition by concordant representatives. [Oriented lattices](GaussSecond/Classical/Lattice.lean) prove that the product is independent of every choice.
2. [Ambiguous](GaussSecond/Classical/Ambiguous.lean) counts elements of order dividing two. A marked reflection gives one of [two normal forms](GaussSecond/Classical/Labels.lean). Each ambiguous class occurs [twice for negative determinants and four times for positive ones](GaussSecond/Classical/Fiber.lean). This also handles $D=-1$.
3. [Complete](GaussSecond/Classical/Complete.lean) combines the signs at odd prime divisors and the admissible signs modulo eight. [CharacterEquality](GaussSecond/Classical/CharacterEquality.lean) checks that the vector detects agreement of every individual character. The [square map calculation](GaussSecond/Counting.lean) gives art. 261 on this class group. At most half of the formal vectors occur.
4. [Projection](GaussSecond/Classical/Projection.lean) specializes the bound to $D=p^*$ and $D=pq$. [ThreeForms](GaussSecond/Classical/ThreeForms.lean) uses the principal form, its negative and $(q,0,-p)$ to finish the case $p,q\equiv3\pmod4$. [Law](GaussSecond/Classical/Law.lean) derives the signed and product laws. [Supplements](GaussSecond/Classical/Supplements.lean) includes the second argument of art. 262 VI with $D=2p$.

The modern ingredients are oriented ideal multiplication and a count of reflections using norm-one units. The principal genus theorem of art. 286 is neither required nor asserted.

## Prime-power descent

Start with [Reciprocity](GaussSecond/Reciprocity.lean). In the difficult case $p,q\equiv3\pmod4$, [Genera](GaussSecond/Genera.lean) places the three forms $(1,0,-pq),(-1,0,pq),(q,0,-p)$ under the same bound of two complete characters. [Character](GaussSecond/Character.lean) justifies evaluating the components on different axes.

| Stage | Files | Result |
|---|---|---|
| Proper equivalence and products | [Reduction](GaussSecond/Reduction.lean), [Lift](GaussSecond/Lift.lean), [Composition](GaussSecond/Composition.lean), [Order](GaussSecond/Order.lean) | A compatible sequence of forms and a primitive norm representation of a positive prime power |
| Diagonal forms | [Pell](GaussSecond/Pell.lean), [Pair](GaussSecond/Pair.lean) | Resolve the sign and give the determinant-one changes of variables |
| Removing factors of two | [Descent](GaussSecond/Descent.lean), [OddOrder](GaussSecond/OddOrder.lean) | Halve the exponent while retaining primitivity |
| Character restrictions | [One](GaussSecond/One.lean), [Two](GaussSecond/Two.lean) | One principal character for a signed prime, equal characters for the product of two primes congruent to 3 modulo 4 |
| Supplementary laws | [Small](GaussSecond/Small.lean), [Eight](GaussSecond/Eight.lean), [EvenPell](GaussSecond/EvenPell.lean), [Supplements](GaussSecond/Supplements.lean) | Necessary and sufficient conditions for $-1,2,-2$ |
| Abstract count | [Counting](GaussSecond/Counting.lean) | The general bound from the fibers of the squaring map |

The concrete arithmetic specializes Gauss's approach to the determinants used in art. 262. It proves the required character restrictions by composition and descent on a sequence of forms for each prime. In particular `genus_two` proves a stronger assertion than the numerical upper bound. The abstract finite-group calculation in `genus_bound` is checked separately. Only the class group proof above uses the general count to derive reciprocity.

## Build

The project uses Lean 4.34.1 and Mathlib at the matching release. Install elan and run from this directory.

```sh
mapfile -t mods < <(awk '/^import Mathlib\./ {print $2}' GaussSecond/*.lean GaussSecond/Classical/*.lean | sort -u)
lake exe cache get "${mods[@]}"
lake build
bash audit.sh --classical axioms
bash audit.sh --classical graph
bash audit.sh axioms
bash audit.sh graph
```

For independent replay on Linux x86-64, use the pinned `con-leche` executable. Its release and SHA-256 appear in the [workflow](../.github/workflows/gauss-second.yml). It can be installed separately from the project toolchain.

```sh
mkdir -p .lake/checker
curl --retry 3 -fsSL https://github.com/leanprover/lean4/releases/download/v4.38.0-rc2/lean-4.38.0-rc2-linux.tar.zst |
  tar --zstd -xOf - lean-4.38.0-rc2-linux/bin/con-leche > .lake/checker/con-leche
echo 'ffc7a69740a5c2c53a9a580221adf0b5cb3ce405679e312a356e42f16492a621  .lake/checker/con-leche' | sha256sum -c -
chmod +x .lake/checker/con-leche
export PATH="$PWD/.lake/checker:$PATH"
bash audit.sh --classical --replay
bash audit.sh --replay
```

Each command runs the selected build, statement checks, axiom audit, dependency walk and independent replay. The reports are kept separately in `.lake/gauss-classical-audit/` and `.lake/gauss-audit/`. For the reciprocity theorems alone import `GaussSecond.Classical.Law` or `GaussSecond.Reciprocity`. To build one route use `lake build +GaussSecond.Classical` or `lake build +GaussSecond`.
