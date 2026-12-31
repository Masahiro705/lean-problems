# Gauss’s second proof of quadratic reciprocity

[![GaussSecond](https://github.com/Masahiro705/lean-problems/actions/workflows/gauss-second.yml/badge.svg?branch=main)](https://github.com/Masahiro705/lean-problems/actions/workflows/gauss-second.yml)

[Statement](../PROBLEM.md#gausssecond) · [Japanese mathematical notes](RESEARCH.md) · [Verification record](VERIFICATION.md) · [First edition, arts. 260–262](https://www.e-rara.ch/download/pdf/1706930.pdf#page=50)

[`GaussSecond.quadratic_reciprocity`](GaussSecond/Reciprocity.lean) proves, for distinct odd primes $p,q$,

$$
\left(\frac{p}{q}\right)\left(\frac{q}{p}\right)=(-1)^{\lfloor p/2\rfloor\lfloor q/2\rfloor}.
$$

The formal hypotheses are just `[Fact p.Prime] [Fact q.Prime]`, `p ≠ 2`, `q ≠ 2` and `p ≠ q`. The modulus is the first argument of `legendreSym`. [Audit.lean](Audit.lean) checks this type explicitly. The signed formulation, an implication for composite moduli and all three supplements are also proved.

## Reading the proof

Start with [Reciprocity](GaussSecond/Reciprocity.lean). In the difficult case $p,q\equiv3\pmod4$, [Genera](GaussSecond/Genera.lean) places the three forms $(1,0,-pq),(-1,0,pq),(q,0,-p)$ under the same bound of two complete characters. [Character](GaussSecond/Character.lean) justifies evaluating the components on different axes.

| Stage | Files | Result |
|---|---|---|
| Proper equivalence and products | [Reduction](GaussSecond/Reduction.lean), [Lift](GaussSecond/Lift.lean), [Composition](GaussSecond/Composition.lean), [Order](GaussSecond/Order.lean) | A compatible sequence of forms and a primitive norm representation of a positive prime power |
| Diagonal forms | [Pell](GaussSecond/Pell.lean), [Pair](GaussSecond/Pair.lean) | Resolve the sign and give the determinant-one changes of variables |
| Removing factors of two | [Descent](GaussSecond/Descent.lean), [OddOrder](GaussSecond/OddOrder.lean) | Halve the exponent while retaining primitivity |
| Character restrictions | [One](GaussSecond/One.lean), [Two](GaussSecond/Two.lean) | One principal character for a signed prime, equal characters for the product of two primes congruent to 3 modulo 4 |
| Supplementary laws | [Small](GaussSecond/Small.lean), [Eight](GaussSecond/Eight.lean), [EvenPell](GaussSecond/EvenPell.lean), [Supplements](GaussSecond/Supplements.lean) | Necessary and sufficient conditions for $-1,2,-2$ |
| Abstract count | [Counting](GaussSecond/Counting.lean) | The general bound from the fibers of the squaring map |

The concrete arithmetic specializes Gauss's approach to the determinants used in art. 262. It proves the required character restrictions by composition and descent on a sequence of forms for each prime. In particular `genus_two` proves a stronger assertion than the numerical upper bound. The abstract finite-group calculation in `genus_bound` is checked separately. This project does not construct the entire group of proper classes for arbitrary determinants or formalize the general principal genus theorem.

## Build

The project uses Lean 4.34.1 and Mathlib at the matching release. Install elan and run from this directory.

```sh
mapfile -t mods < <(awk '/^import Mathlib\./ {print $2}' GaussSecond/*.lean | sort -u)
lake exe cache get "${mods[@]}"
lake build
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
PATH="$PWD/.lake/checker:$PATH" bash audit.sh --replay
```

The last command runs the full build, type and axiom checks, dependency audit and independent replay. The output directory is `.lake/gauss-audit/`. The main theorem alone requires only `import GaussSecond.Reciprocity`. The umbrella import `GaussSecond` also exposes the supplementary laws and the abstract count.
