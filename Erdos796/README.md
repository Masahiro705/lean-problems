# Erdős #796 · The variational constant Γ

[Proof notes in Japanese](RESEARCH.md) · [Verification record](VERIFICATION.md) · [Search and certificates](search/) · [History](../history.md)

The cofactor model for [Erdős #796](https://www.erdosproblems.com/796) asks how large a weighted sum can be when the sets contributing to it must satisfy pairwise restrictions on their products. The following strict bounds are verified in Lean 4.37.1.

$$
\boxed{\frac{99669818685162109}{157219998774599250}<\Gamma<\frac{31}{8}}
$$

The lower endpoint is approximately 0.6339512750. The upper endpoint is 3.875. The previous interval in [Gajjala's development](https://github.com/rishigajjala/erdos-796-lean/blob/37f72e245ffec2bc31326d2388547f05ab02f13c/Erdos796/FullProof.lean) was $4/15\le\Gamma<13$.

## What the constant measures

Choose finite sets $U_j\subseteq\{1,\ldots,j\}$. In each product $U_i\times U_j$, every integer may occur as $uv$ at most twice. Both orders count, equal factors count and $i=j$ is allowed. This convention differs from the original problem's $a<b$ rule.

Write $e_j=|U_j|-1-\pi(j)$. The [original definition](Erdos796/Core.lean) takes the supremum of the following scores over compatible families for which the series is summable.

$$
F(U)=\sum_{j\ge1}\frac{e_j}{j(j+1)}.
$$

In the upstream asymptotic formula, the second-order constant is $1+M+\Gamma$, with $M$ the Meissel–Mertens constant. This project studies the $\Gamma$ contribution.

## From finite witnesses to an infinite maximum

A prefix through index $J$ extends to an infinite family by adding all new primes to $U_J$. Its excess stays constant beyond $J$. This turns the tail into an exact rational term. Define $L_J$ as the maximum over all compatible prefixes of

$$
P_J(U)=\sum_{j=1}^J\frac{e_j}{j(j+1)}+\frac{e_J}{J+1}.
$$

1. **Certify the first improvement.** The [25-index construction](Gamma796/Witness25.lean) has five unit increases in excess, at $6,10,20,21,25$. Their reciprocal sum is $283/700$. The [general checker](Gamma796/Checker.lean) proves equivalence between finite verification and the mathematical conditions, including the claimed score.
2. **Find a stronger witness.** The [150-index construction](Gamma796/Witness150.lean) uses 15 parent sets and scores $4043305624291/6378352013250$. The [bit-set checker](Gamma796/Fast.lean) counts products in each ordered pair of parents. Lean checks the complete score separately.
3. **Improve every finite witness.** Pick fresh primes $J<p<q$. Extend up to $q^2$, remove 1 from that last set if present, and insert $p^2,q^2$. This gains at least $1/q^2$. [Applying the argument](Gamma796/Bounds.lean) with 151 and 157 and then using strict improvability gives the displayed lower bound.
4. **Bound all families.** The [finite upper certificate](Gamma796/NumericUpper.lean) covers the first 729 indices with three multiplicative grids. A four-cycle would create too many representations. This bounds the initial sum by less than $11/8$. The [integral estimate](Gamma796/Upper.lean) contributes at most $5/2$ beyond index 729.
5. **Pass to the limit.** The [finite maxima](Gamma796/Limit.lean) increase to $\Gamma$, with $L_J<\Gamma$ for every $J$. A [compactness argument](Gamma796/Attain.lean) gives a summable infinite family attaining $\Gamma$. Every maximizer has nondecreasing set sizes with step at most one, and its excess reaches every nonnegative integer.

## An exact series with an error bound

[Enumeration.optimum](Gamma796/Exact.lean) computes each $L_J$ using rational arithmetic. The [series proof](Gamma796/Series.lean) and [error estimate](Gamma796/Rate.lean) give

$$
\Gamma=\sum_{k=0}^{\infty}(L_{k+2}-L_{k+1}),\qquad
0<\Gamma-L_{n^6+1}\le\frac6n+\frac9{2n^2}+\frac1{n^3}\quad(n\ge1).
$$

For every positive integer $t$, the rational $L_{(12t)^6+1}$ is within $1/t$ of $\Gamma$. These intervals determine a unique real number. Exhaustive enumeration already considers $2^{J(J+1)/2}$ possibilities before filtering. The method is impractical for high precision. A closed form and an explicit maximizing family remain open here.

## Verification

From this directory, using elan and Python 3.10 or later, run

```sh
lake exe cache get
bash audit.sh
```

For the small example alone, use `lake build Gamma796.Witness25`. For the exact series alone, use `lake build Gamma796.Series`. Import `Gamma796` for all public results. The declarations are in the `Erdos796` namespace.

The [audit script](audit.sh) checks the sources, builds the proof and regression tests, then runs [31 axiom reports](Audit.lean) with `--trust=0`. The [audited revision](https://github.com/Masahiro705/lean-problems/actions/runs/52570081566) passed with only `propext`, `Classical.choice` and `Quot.sound`. All finite proof computations use kernel reduction. Python supplies candidate data and separate checks.

## Source and scope

The [Erdos796](Erdos796/) directory contains a Lean and Mathlib 4.37.1 port of the 16 modules used here from [Rishikesh Gajjala's 75-module project](https://github.com/rishigajjala/erdos-796-lean/tree/37f72e245ffec2bc31326d2388547f05ab02f13c). The other 59 modules, including components needed for the full asymptotic theorem, are outside this build. The [Gamma796](Gamma796/) directory contains the additional proofs developed with AI assistance. See the [notice](NOTICE) and [license](LICENSE) for attribution.
