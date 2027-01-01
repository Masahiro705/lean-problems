# Erdős #796 · The second-order constant

[Statement](Erdos796/Statement.lean) · [Full proof](Erdos796/FullProof.lean) · [Improved proof](Erdos796/ImprovedProof.lean) · [Verification](VERIFICATION.md) · [Research notes in Japanese](RESEARCH.md) · [History](../history.md)

How many integers can we choose from $\{1,\ldots,n\}$ if no product has more than two representations by distinct chosen factors? Write $g_3(n)$ for this maximum, counting each pair once. The corrected form of [Erdős #796](https://www.erdosproblems.com/796) asks whether there is a second-order constant.

$$
\boxed{g_3(n)=\frac{n\log\log n}{\log n}+(c+o(1))\frac n{\log n},
\qquad \frac{189495}{100000}<c<\frac{5137}{1000}}
$$

The proof identifies the unique constant $c=1+M+\Gamma$. The first two terms come from primes and semiprimes. The third measures how much a compatible family of cofactors can add to this baseline.

## Choose a build

From this directory, run `lake exe cache get` once to fetch precompiled Mathlib files. The pinned toolchain is Lean 4.37.1. Each target can be built directly after a fresh checkout.

| Scope | Build | Build, audit and replay |
|---|---|---|
| Certificates, bounds, series and attainment for $\Gamma$ | `lake build Gamma796` | `bash audit.sh --replay Gamma796` |
| Complete corrected asymptotic, with the original estimates | `lake build Erdos796.FullProof` | `bash audit.sh --replay Erdos796.FullProof` |
| Full proof with the sharper constants and their consequences | `lake build Erdos796.ImprovedProof` | `bash audit.sh --replay Erdos796.ImprovedProof` |

The default `lake build` selects the improved proof. Run `bash audit.sh --replay` to check the import graph and run all three builds, axiom audits and independent replays. Omit `--replay` to skip the independent checker. The audit also needs Python 3.10 or newer. For a small first example, run `lake build Gamma796.Witness25`.

[CI](../.github/workflows/erdos796.yml) runs each target on a fresh runner. For each one, the bundled `con-leche` checks every declaration named by its axiom audit and all their transitive dependencies in verified mode. The [verification record](VERIFICATION.md) explains how the three sets of declarations are selected.

The first two targets share definitions and [one proof of the exact canonical tail](Erdos796/CanonicalScore.lean). The first avoids the analytic number theory modules. The second uses none of the new `Gamma796` results. The third imports both, so Lake can reuse their compiled modules. The [source check](scripts/check_sources.py) verifies this separation and reports any unbuilt proof files.

## Where the constant comes from

1. [Structural reduction](Erdos796/StructuralFiniteBound.lean) compares the extremal problem with a finite cofactor model. The discarded contributions are $o(n/\log n)$.
2. [The model limit](Erdos796/CofactorModelLimitProof.lean) identifies the normalized difference from the prime and semiprime baseline with $\Gamma$. It combines finite prefixes, a uniform tail bound and canonical extensions.
3. [The prime number theorem](Erdos796/PrimeNumberTheoremProof.lean) gives the contribution $1$. [The semiprime estimate](Erdos796/SemiprimeAsymptoticProof.lean) gives $M$, where $M=\lim_{x\to\infty}(\sum_{p\le x}1/p-\log\log x)$. Controlling accumulated errors requires a quantitative estimate for $\theta(x)-x$. The [local proof](PrimeNumberTheoremAnd/MediumPNT.lean) supplies a rate for $\psi$, and Mathlib bounds the difference $\psi-\theta$.
4. [FullProof](Erdos796/FullProof.lean) assembles these results with no unproved inputs. [ImprovedProof](Erdos796/ImprovedProof.lean) uses uniqueness of the limit to transfer the new estimates to every possible second-order constant.

The [lower estimate for $M$](Erdos796/MertensLower.lean) compares an Euler product through $m^3$ with the harmonic sum through $m^6$. The [upper estimate](Erdos796/MertensSharper.lean) uses the cutoff at 100 and counts the contributions of proper prime powers. Together they give $7/100\le M<21/40$. The [certified series](Erdos796/MertensCertified.lean) strengthens this to $261/1000<M<262/1000$ and gives a [rational approximation](Erdos796/MertensApprox.lean) with error at most $4/n$. In combination with the cofactor approximation, `secondOrderApprox_spec` gives a rational value within $1/t$ of the full constant for every positive integer $t$. The corresponding estimate for the cofactor term is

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

## From finite witnesses to an infinite maximum

A prefix through index $J$ extends to an infinite family by adding all new primes to $U_J$. Its excess stays constant beyond $J$. This turns the tail into an exact rational term. Define $L_J$ as the maximum over all compatible prefixes of

$$
P_J(U)=\sum_{j=1}^J\frac{e_j}{j(j+1)}+\frac{e_J}{J+1}.
$$

1. **Certify the first improvement.** The [25-index construction](Gamma796/Witness25.lean) has five unit increases in excess, at $6,10,20,21,25$. Their reciprocal sum is $283/700$. The [general checker](Gamma796/Checker.lean) proves equivalence between finite verification and the mathematical conditions, including the claimed score.
2. **Find a stronger witness.** The [150-index construction](Gamma796/Witness150.lean) uses 15 parent sets and scores $4043305624291/6378352013250$. The [bit-set checker](Gamma796/Fast.lean) counts ordered products within a pair of parents. Swapping coordinates preserves multiplicities, so 120 scans cover all 225 pairs, including the diagonal. Lean checks the complete score separately.
3. **Improve every finite witness.** Pick fresh primes $J<p<q$. Extend up to $q^2$, remove 1 from that last set if present, and insert $p^2,q^2$. This gains at least $1/q^2$. [Applying the argument](Gamma796/Bounds.lean) with 151 and 157 and then using strict improvability gives the displayed lower bound.
4. **Bound all families.** The [finite upper certificate](Gamma796/NumericUpper.lean) covers the first 729 indices with three multiplicative grids. A four-cycle would create too many representations. This bounds the initial sum by less than $11/8$. The [integral estimate](Gamma796/Upper.lean) contributes at most $5/2$ beyond index 729.
5. **Pass to the limit.** The [finite maxima](Gamma796/Limit.lean) increase to $\Gamma$, with $L_J<\Gamma$ for every $J$. A [compactness argument](Gamma796/Attain.lean) gives a summable infinite family attaining $\Gamma$. Every maximizer has nondecreasing set sizes with step at most one, and its excess reaches every nonnegative integer.

## An exact series with an error bound

[Enumeration.optimum](Gamma796/Exact.lean) is the original exact rational reference. The new [Envelope.fastOptimum](Gamma796/EnvelopePrimes.lean) returns exactly the same rational value at every cutoff, by optimizing compatible parent pools using a certified branch-and-bound search and forced large primes. [LP-002 benchmark and proof map](ENVELOPE-JA.md) describes the algorithm and measurements. The [series proof](Gamma796/Series.lean) and [error estimate](Gamma796/Rate.lean) give

$$
\Gamma=\sum_{k=0}^{\infty}(L_{k+2}-L_{k+1}),\qquad
0<\Gamma-L_{n^6+1}\le\frac6n+\frac9{2n^2}+\frac1{n^3}\quad(n\ge1).
$$

For every positive integer $t$, the rational $L_{(12t)^6+1}$ is within $1/t$ of $\Gamma$. These intervals determine a unique real number. The old exhaustive enumeration considers $2^{J(J+1)/2}$ possibilities before filtering. The new algorithm enumerates individual compatible parents and bounds each completion by a trace envelope. It is much faster at small cutoffs, but even the new worst-case precision cutoff is impractical for high precision. The full `secondOrderApprox` uses the new evaluator, with an equality to the old rational expression. A closed form and an explicit maximizing family remain open here.

## From the series to the asymptotic

The theorem `hasSecondOrderConstant_iff_approximations` says that $c$ is the second-order constant precisely when, for every positive integer $t$,

$$
0<c-\left(1+M+L_{(12t)^6+1}\right)<1/t.
$$

This bounds the error in the constant relative to $1+M$. The theorem `g3_eventually_between_certified` bounds $g_3(n)$ between the two curves obtained by substituting $189495/100000$ and $5137/1000$ for $c$. It gives no explicit threshold in $n$.

## Sources and verification

All 75 modules of [Rishikesh Gajjala's development](https://github.com/rishigajjala/erdos-796-lean/tree/37f72e245ffec2bc31326d2388547f05ab02f13c) have counterparts in [Erdos796/](Erdos796/). The port adapts the argument to the pinned Mathlib API. The local [PrimeNumberTheoremAnd/](PrimeNumberTheoremAnd/) library contains the 13 modules needed for the quantitative prime estimate. [Mertens.lean](Erdos796/Mertens.lean) contains the required elementary estimates from the [same source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/b47896b36cc6e36559189281330930ecf25fae7a). No separate checkout of either development is needed.

The [Gamma796/](Gamma796/) results and strengthened estimates were developed with AI assistance. The [verification record](VERIFICATION.md) lists the declarations checked and the toolchain. The [search code](search/) supplies candidate data. The Lean proofs check the certificates independently. See the [notice](NOTICE) and [license](LICENSE) for credits.
