# Problem catalogue

[Home](README.md) · [History](history.md) · [Entry guide](#recording-an-entry)

Catalogue numbers are permanent and record the order of first addition to `main`, from oldest to newest. Each number links to the first commit that added the project; proof revisions do not change the number.

| No. | ID | Area | Current result | Evidence |
|---:|---|---|---|---|
| [1](https://github.com/Masahiro705/lean-problems/commit/83ecc53e80e37006253a789584a72d83f533325e) | [Erdos796](#erdos796) | Multiplicative combinatorics | Second-order asymptotic with $189495/100000<c<5137/1000$ | [Proof](Erdos796/Erdos796/ImprovedProof.lean) · [Audit](Erdos796/VERIFICATION.md) |
| [2](https://github.com/Masahiro705/lean-problems/commit/17552a828ccf312e1011cadb225f5b2705c462e3) | [FLT](#flt) | Diophantine equations | Fermat’s Last Theorem for every $n\ge 3$ | [Proof](FLT/FLT.lean) · [Audit](FLT/VERIFICATION.md) |
| [3](https://github.com/Masahiro705/lean-problems/commit/1e047b03a540899fad3e8c40d2a4a6acabb0b7da) | [Sigma4](#sigma4) | Multiplicative number theory | Non-injectivity of $\sigma_4$ on positive integers | [Proof](Sigma4/Sigma4.lean) · [Audit](Sigma4/VERIFICATION.md) |
| [4](https://github.com/Masahiro705/lean-problems/commit/a53e40f362341220cf6f11250efe9c3ea5b20d0b) | [GaussSecond](#gausssecond) | Binary quadratic forms | Quadratic reciprocity and its three supplementary laws | [Class group](GaussSecond/GaussSecond/Classical/Law.lean) · [Descent](GaussSecond/GaussSecond/Reciprocity.lean) · [Audit](GaussSecond/VERIFICATION.md) |
| [5](https://github.com/Masahiro705/lean-problems/commit/f6de1a8d1adfcfa30219ea4ba8d163e6c9d05d71) | [26Jyoyakesshyo](#26jyoyakesshyo) | Olympiad mathematics | Six final-round solutions | [Statements and proofs](26Jyoyakesshyo/README.md) · [Audit](26Jyoyakesshyo/Audit.lean) |
| [6](https://github.com/Masahiro705/lean-problems/commit/8c4ba919a9bd3d6c089c9637426dbfa1f802e811) | [GaussFourth](#gaussfourth) | Quadratic Gauss sums | Gauss’s original finite-prime product (§32), and reciprocity (§33) | [Proof](GaussFourth/GaussFourth/Product.lean) · [Audit](GaussFourth/VERIFICATION.md) |
| [7](https://github.com/Masahiro705/lean-problems/commit/d0e3ffe5dc58fcba7bbe76386b668e213f5d170c) | [TriangleData](#triangledata) | Euclidean geometry | Six equivalent tests, exact rational coordinate criterion, integer-only verifier and circumcircle | [Proof](TriangleData/TriangleData.lean) · [Audit](TriangleData/VERIFICATION.md) |
| [8](https://github.com/Masahiro705/lean-problems/commit/c50d5c84644211de0adcc30f4471f7afd05b4368) | [FiniteCircle](#finitecircle) | Finite topology | Exact homotopy classes and count between crowns, including arbitrary crown cores | [Proof](FiniteCircle/FiniteCircle/Endpoints.lean) · [Audit](FiniteCircle/VERIFICATION.md) |
| [9](https://github.com/Masahiro705/lean-problems/commit/43eeb10cf4d305b637957acece3ba1d4e90e3372) | [AntiInductiveDice](#antiinductivedice) | Probability | A wins more often exactly at four rolls; B wins more often at every other positive n | [Proof](AntiInductiveDice/AntiInductiveDice/Result.lean) · [Audit](AntiInductiveDice/VERIFICATION.md) |
| [10](https://github.com/Masahiro705/lean-problems/commit/ac28209121b082eecda0d2895046f3e41e8587ea) | [RubikRU](#rubikru) | Finite groups and graph metrics | R/U groups of orders 29,160 and 73,483,200; exact 2×2×2 diameters 17 and 14 | [Proof](RubikRU/README.md) · [Audit](RubikRU/VERIFICATION.md) |

## Erdos796

Catalogue no. 1.

**Erdős #796 · The second-order constant for multiplicative representations**

[Original problem](https://www.erdosproblems.com/796) · [Upstream proof](https://github.com/rishigajjala/erdos-796-lean/tree/37f72e245ffec2bc31326d2388547f05ab02f13c) · [Project](Erdos796/) · [Research notes](Erdos796/RESEARCH.md)

### Question and scope

Let $g_3(n)$ be the maximum size of a subset $A$ of $\{1,\ldots,n\}$ such that every positive integer has at most two representations $ab$ with $a,b\in A$ and $a<b$. Erdős asked whether there is a constant $c$ for which

$$
g_3(n)=\frac{n\log\log n}{\log n}+(c+o(1))\frac{n}{\log n}.
$$

Rishikesh Gajjala's [formalization](https://github.com/rishigajjala/erdos-796-lean/blob/37f72e245ffec2bc31326d2388547f05ab02f13c/Erdos796/FullProof.lean) gives $c=1+M+\Gamma$, where $M$ is the Meissel–Mertens constant. This repository includes the arguments from all 75 modules of the original development. The [full target](Erdos796/Erdos796/FullProof.lean) proves the limit. The [improved target](Erdos796/Erdos796/ImprovedProof.lean) identifies its unique value by finite rational approximations to both $M$ and $\Gamma$. The theorem `secondOrderApprox_spec` bounds the error of the full rational approximation by $1/t$ for every positive integer $t$. The [certified clique-envelope optimizer](Erdos796/ENVELOPE-JA.md) returns the same finite rational optima with branch-and-bound and isolated-prime reduction.

### The formal question

[Core.lean](Erdos796/Erdos796/Core.lean) takes the maximum over the filtered power set of $[1,n]$. [Statement.lean](Erdos796/Erdos796/Statement.lean) defines `HasSecondOrderConstant c` as convergence of $(g_3(n)-n\log\log n/\log n)/(n/\log n)$ to $c$ as $n\to\infty$. The conclusion is unaffected by values at $n=0,1$.

Choose $U_j\subseteq\{1,\ldots,j\}$ for every $j\ge 0$. For all $i,j,m$, require that at most two **ordered pairs** in $U_i\times U_j$ have product $m$. This includes $i=j$ and equal factors. The distinction from the original counting convention matters. For example, $\{1,2,4\}$ fails the cofactor test because the ordered pairs $(1,4),(2,2),(4,1)$ all give 4.

Put $e_j=|U_j|-1-\pi(j)$. The [definition of Γ](Erdos796/Erdos796/Core.lean) takes the supremum of $\sum_{j\ge1}e_j/(j(j+1))$ over compatible families with summable scores. The finite problem freezes the excess after $J$ by appending only new primes. Its optimum is

$$
L_J=\max_{U_0,\ldots,U_J}\left(\sum_{j=1}^J\frac{e_j}{j(j+1)}+\frac{e_J}{J+1}\right),
$$

where the same compatibility constraints hold through $J$.

### Results

All declarations below are in the namespace `Erdos796`. The links open their proofs.

| Result | Lean declaration |
|---|---|
| The normalized error converges to $1+M+\Gamma$, proving the existential statement. | [hasSecondOrderConstant, erdosProblem796](Erdos796/Erdos796/FullProof.lean) |
| $261/1000<M<262/1000$. | [mertens_certified_bounds](Erdos796/Erdos796/MertensCertified.lean) |
| There is a unique second-order constant and $189495/100000<c<5137/1000$. The corresponding strict inequalities for $g_3(n)$ hold eventually. | [hasSecondOrderConstant_iff, erdosProblem796_certified, g3_eventually_between_certified](Erdos796/Erdos796/ImprovedProof.lean) |
| A computable rational approximation to the full $c$ has error below $1/t$ for each $t\ge1$. | [secondOrderApprox_spec](Erdos796/Erdos796/ImprovedProof.lean) |
| Exact branch-and-bound optimizer equals the reference finite optimum at every cutoff. | [Envelope.fastOptimum_eq](Erdos796/Gamma796/EnvelopePrimes.lean) |
| Approximations to $c-1-M$ characterize the limit, with error below $1/t$ for each $t\ge1$. | [hasSecondOrderConstant_iff_approximations](Erdos796/Erdos796/ImprovedProof.lean) |
| A finite check succeeds exactly when the prefix is compatible and the claimed rational score is correct. | [FiniteCertificate.verify_iff](Erdos796/Gamma796/Checker.lean) |
| The five-parent certificate gives $283/700\le\Gamma$. | [lower25](Erdos796/Gamma796/Witness25.lean) |
| A 15-parent certificate gives $4043305624291/6378352013250\le\Gamma$. | [lower150](Erdos796/Gamma796/Witness150.lean) |
| Two fresh prime squares improve any canonical certificate. In particular $L_J<\Gamma$ for every $J$. | [prefixScore_add_squares, finiteOptimum_lt_Gamma](Erdos796/Gamma796/Limit.lean) |
| The improved interval is $99669818685162109/157219998774599250 < \Gamma < 31/8$. | [Gamma_bounds_improved](Erdos796/Gamma796/Bounds.lean) |
| $\Gamma=\sum_{k\ge0}(L_{k+2}-L_{k+1})$ with a certified truncation error. | [Enumeration.Gamma_eq_series, series_remainder](Erdos796/Gamma796/Series.lean) |
| A compatible summable family attains $\Gamma$. Every maximizer takes every nonnegative integer as an excess. | [Gamma_attained, maximizer_excess_hits](Erdos796/Gamma796/Attain.lean) |

**What remains.** The [rational algorithm](Erdos796/Gamma796/Exact.lean) guarantees error below $1/t$ for every positive integer $t$. Its exhaustive enumeration grows as $2^{J(J+1)/2}$ before filtering. A practical evaluation method, a closed form and an explicit maximizing family are still unknown here. The search witnesses carry no claim of finite optimality.

### Verification and provenance

- [Lean 4.37.1](Erdos796/lean-toolchain) · [Mathlib revision](Erdos796/lakefile.toml) · [Reproduction steps](Erdos796/README.md)
- [All three declaration audits and test results](Erdos796/VERIFICATION.md) · [Release history](history.md)
- [Upstream attribution](Erdos796/NOTICE) · [License for the port](Erdos796/LICENSE) · [Exploration and independent arithmetic checks](Erdos796/search/)

The numerical estimates, general checker, effective convergence and structural results were developed with AI assistance. The upstream argument and the later extensions are credited separately. No claim of priority or independent peer review is intended.

---

## FLT

Catalogue no. 2.

**Fermat’s Last Theorem · Arithmetic tensor geometry**

[Project](FLT/) · [Proof notes](FLT/RESEARCH.md) · [Verification](FLT/VERIFICATION.md) · [Earlier Lean proof](https://github.com/AndrewVSutherland2/FLTspeedrun/tree/80ee2f267a0a1feeb003d9f4048b68bd951fedc9/proof-lines)

For all natural numbers $n\ge3$ and positive integers $x,y,z$, one has $x^n+y^n\ne z^n$. The [root declaration](FLT/FLT.lean) is `fermatLastTheorem : FermatLastTheorem`. Mathlib states the condition on the bases as nonvanishing in $\mathbb N$. [Audit.lean](FLT/Audit.lean) checks the explicit formulation using positivity as well.

The [spectral inequality](FLT/FLT/ATG/Spectral/Bounds/Inequality.lean) and [diagonal argument](FLT/FLT/Obstruction.lean) are part of the project. The [reduction](FLT/FLT/Reduction.lean) proves the theorem using those results and the elementary cases. No Beal or abc conjecture is assumed.

An additional [optimality theorem](FLT/FLT/Optimality.lean), `OAI.NumberTheory.Beal.Cyclic.Fiber.optimal_bits`, minimizes integer cutoff exponents within the specified family of local estimates. This result concerns the height bounds, with no claim about the length or running time of all FLT proofs.

---

## Sigma4

Catalogue no. 3.

**Non-injectivity of the sum of fourth powers of divisors**

[Project](Sigma4/) · [Proof notes](Sigma4/RESEARCH.md) · [Verification](Sigma4/VERIFICATION.md) · [Earlier Lean proof and data](https://github.com/magna2645/sigma4-noninjectivity/tree/9c7f0b21626408b94371b42453cdb8e48aa37bdc)

For $n\ge 1$, write $\sigma_4(n)=\sum_{d\mid n}d^4$. There are distinct positive integers with equal $\sigma_4$. The [root file](Sigma4/Sigma4.lean) states this both as `Sigma4.not_injective` on the subtype of positive naturals and as `Sigma4.sigma_four_not_injective` using Mathlib’s arithmetic function on inputs in `ℕ+`.

The proof uses 551,500 primes selected from the combined data of magna and [Yuuki Miwa](https://hexagonmath.org/2612.11545v1). It counts central patterns on a forest of 211,070 rows and uses the majority signs from 14,873 triples in the [local ATG comparison](Sigma4/S4Lean/Local.lean) for the remaining 101,062 rows. The [implication for the exact arrays](Sigma4/S4Lean/Concrete.lean) and [one compiled computation](Sigma4/S4Lean/Evaluation.lean) are checked separately. The theorem does not identify a particular pair, bound the smallest collision or estimate the number of preimages.

---

## GaussSecond

Catalogue no. 4.

**Quadratic reciprocity · Gauss’s second proof**

[Project](GaussSecond/) · [Mathematical notes](GaussSecond/CLASSICAL-JA.md) · [Verification](GaussSecond/VERIFICATION.md) · [Gauss, Disquisitiones arithmeticae, 1801, arts. 260–262](https://www.e-rara.ch/download/pdf/1706930.pdf#page=50)

For distinct odd primes $p,q$, [`GaussSecond.ClassicalProof.quadratic_reciprocity`](GaussSecond/GaussSecond/Classical/Law.lean) proves

$$
\left(\frac{p}{q}\right)\left(\frac{q}{p}\right)=(-1)^{\lfloor p/2\rfloor\lfloor q/2\rfloor}.
$$

The [supplements](GaussSecond/GaussSecond/Classical/Supplements.lean) characterize the odd primes for which $-1,2,-2$ are squares. For every nonsquare integer $D=b^2-ac$, the [proper class group](GaussSecond/GaussSecond/Classical/Group.lean) uses properly primitive forms $ax^2+2bxy+cy^2$, positive definite when $D<0$. The [ambiguous class formula](GaussSecond/GaussSecond/Classical/Ambiguous.lean) and the [complete character bound](GaussSecond/GaussSecond/Classical/Complete.lean) give the two specializations used in art. 262. The earlier [descent proof](GaussSecond/RESEARCH.md) remains available as a separate entry point.

Both proofs include the signed law. The [dependency audit](GaussSecond/scripts/Reachability.lean) follows types and proof bodies across all package boundaries.

---

## 26Jyoyakesshyo

Catalogue no. 5.

**2026 Joya finals · Six problems**

[Source post by @1468_math](https://x.com/1468_math/status/2138575897838121407) · [Statements and solutions in Japanese](26Jyoyakesshyo/README.md) · [Diagram](26Jyoyakesshyo/Problem3.svg) · [Audit](26Jyoyakesshyo/Audit.lean)

The statements use the six supplied Japanese questions in order. The final statements are `Jyoya.Problem3.full` and `Jyoya.ProblemN.solution` for $N=1,2,4,5,6$. The [semantic checks](26Jyoyakesshyo/Jyoya/Semantics/) are included in the same library and independent replay.

1. [Divisors](26Jyoyakesshyo/Jyoya/Problem1.lean) characterize the positive products of consecutive integers.
2. [Cyclic intervals](26Jyoyakesshyo/Jyoya/Problem2.lean) require exactly $n-\gcd(n,k)$ simultaneous intersection/union moves for $1\le k<n$.
3. [Incenter geometry](26Jyoyakesshyo/Jyoya/Problem3.lean) proves existence and uniqueness of the entire construction, the order $Y,B,D,C$ and $\pi/2<\angle AHD=\angle AID<\pi$ from noncollinearity and $AB<AC$.
4. [The functional equation](26Jyoyakesshyo/Jyoya/Problem4.lean) has exactly the reciprocal function on the positive reals.
5. [The prime pair](26Jyoyakesshyo/Jyoya/Problem5.lean) is uniquely $(17,3)$.
6. [The polynomial identity](26Jyoyakesshyo/Jyoya/Problem6.lean) has $2^n$ distinct degree-$n$ solutions for $n>0$. The aggregate sum of squared roots, with multiplicity, is $(4n+1)2^{n-1}$.

[Lean 4.33.1 and the dependency lock](26Jyoyakesshyo/lake-manifest.json) · [Build and replay](.github/workflows/26jyoyakesshyo.yml) · [History](history.md)

---

## GaussFourth

Catalogue no. 6.

**Quadratic reciprocity · Gauss's fourth proof, Summatio §§32–33**

Let N be the product of a finite set of distinct odd primes, and let m count those congruent to 3 modulo 4. The Legendre-symbol product $\prod_{p\mid N}(N/p\mid p)$ equals $(-1)^{m(m-1)/2}$. The two-prime specialization is the ordinary quadratic reciprocity law.

The [proof](GaussFourth/GaussFourth/Product.lean) reduces the general statement to the exact signed Gauss-sum evaluation by a twisted CRT substitution and finite product identity. [Appendix](GaussFourth/APPENDIX.md) credits the signed evaluation and square-fiber ingredients and describes the new integration proof and comparisons with other Lean routes. The [audit](GaussFourth/VERIFICATION.md) checks prior reciprocal-law dependencies and independent replay.

[Japanese derivation](GaussFourth/RESEARCH-JA.md) · [Original source §§32–33](https://la.wikisource.org/wiki/Summatio_quarundam_serierum_singularium#32.) · [Dedicated CI](.github/workflows/gauss-fourth.yml)

---

## TriangleData

Catalogue no. 7.

**Euclidean triangles from independent side and angle data**

For $a,b,c>0$ and $A,B,C$ strictly between zero and $\pi$, [`TriangleData.full`](TriangleData/TriangleData.lean) characterizes the existence of noncollinear points realizing all six measurements. Either cosine system implies the angle sum. Given both the sine ratios and the symmetric quadratic equality, the angle sum is equivalent to $a\le b+c$, $b\le c+a$ and $c\le a+b$. The [direct proof](TriangleData/TriangleData/WeakTriangle.lean) derives all three cosine equations and then strict inequalities. The realizing congruence class is unique and so is the ambient isometry matching any two labelled realizations.

The [Japanese proof](TriangleData/PROOF-JA.md) develops the equivalence discussed by [Sin Hitotumatu](https://same.su-gaku.net/sankakudouchi) and gives three counterexamples without the angle sum. The [dependency and replay audit](TriangleData/VERIFICATION.md) checks that the only reachable Mathlib Euclidean geometry declarations are the two angle definitions.

The LP-003 extension constructs exact coordinates when the Heron discriminant is a square in the chosen ordered field. An integer-only verifier decides whether three rational side lengths and three rational angle cosines realize a unique congruence class. A successful rational coordinate result realizes the actual Euclidean side and angle measurements. The normalized circumcenter is unique and its squared radius is $(abc)^2/H$. [Exact construction and measurements](TriangleData/EXACT-JA.md).

[Scope and reproduction](TriangleData/README.md) · [Independent CI](.github/workflows/triangle-data.yml)

---

## FiniteCircle

Catalogue no. 8.

**Unbased homotopy classes between finite circles**

For the $2m$-point and $2n$-point alternating crowns, let $k$ be the winding number obtained by summing signed edge displacements and dividing by $2n$. There is one class when $|k|n<m$, $n$ singleton classes when $|k|n=m$, and no maps otherwise. The [proof](FiniteCircle/FiniteCircle/Endpoints.lean) connects finite comparison chains with actual topological homotopy. [Class codes and exact count](FiniteCircle/FiniteCircle/Cardinality.lean) derive the resulting piecewise integer formula. [The generalization](FiniteCircle/FiniteCircle/Spaces.lean) applies to any spaces homotopy equivalent to the respective crowns; [the insertion theorem](FiniteCircle/FiniteCircle/Insert.lean) gives a five-point circle, and the core crowns have no beat points.

[Japanese derivation](FiniteCircle/PROOF-JA.md) · [Previous work](FiniteCircle/APPENDIX.md) · [Verification](FiniteCircle/VERIFICATION.md) · [Independent CI](.github/workflows/finite-circle.yml)

---

## AntiInductiveDice

Catalogue no. 9.

**Anti-inductive dice · Exactly four rolls**

Let two players use independent fair dice with labelled faces A=(1,1,4,4,5,6), B=(0,1,2,6,6,6). Each rolls n times and compares the sum. For every n≥1, [only_four](AntiInductiveDice/AntiInductiveDice/Result.lean) proves that A's win probability is greater than B's if and only if n=4; [all_other](AntiInductiveDice/AntiInductiveDice/Result.lean) proves the strict reverse for every other n. At n=4, the exact counts are 789540 A wins, 789407 B wins, 100669 ties. The difference-distribution convolution is verified for all n, and the shift-and-add evaluator is proved equal to its reference. Exact finite certificates cover 1–31; the direct Fourier estimate covers n≥32, without the Edgeworth theorem used in earlier work.

[Original paper](https://arxiv.org/abs/2503.16306) · [Japanese proof](AntiInductiveDice/PROOF-JA.md) · [Verification](AntiInductiveDice/VERIFICATION.md) · [Independent CI](.github/workflows/anti-inductive-dice.yml)

---

## RubikRU

Catalogue no. 10.

**Rubik's Cube · Two-generator position and twist groups, exact distances**

For a fixed-frame 2×2×2 cube restricted to R/U turns and inverses, the [canonical group isomorphism](RubikRU/RubikRU.lean) identifies the sticker group with (ℤ/3ℤ)^5 ⋊ S₅, with S₅ acting on the six movable corner positions through the K₆ factorization. [Exact group order](RubikRU/RubikRU/Generated.lean) is 29,160. [Independent structural generation](RubikRU/RubikRU/Structural.lean) uses 120 position witnesses, a 12-move pure twist and conjugation, without the distance labels.

[Exact metric theorems](RubikRU/RubikRU/Geometry.lean) give diameters 17 and 14 for QTM and FTM, with an [optimal executable solver](RubikRU/RubikRU/Solver.lean). For 3×3×3 with unmarked centers, the [edge orientation bridge](RubikRU/RubikRU/EdgeGeometry.lean) and [matching-parity characterization](RubikRU/RubikRU/FullCube.lean) give order 73,483,200 without enumerating that group. No full-cube diameter claim.

[Japanese proof](RubikRU/PROOF-JA.md) · [Prior work](RubikRU/APPENDIX.md) · [Verification and benchmark](RubikRU/VERIFICATION.md) · [Dedicated CI](.github/workflows/rubik-ru.yml)

---

## Recording an entry

Keep a stable problem ID and assign the next unused catalogue number when a new problem first enters `main`. List entries in that ascending order and link each number to its initial addition commit once known. Never renumber earlier entries; revisions retain the original number. A short entry can link directly to a Lean file. A larger one can point to a project with pinned dependencies. Preserve earlier claims through [history.md](history.md) when a statement changes.

Every problem has an independent CI workflow and a live status badge in the [root README](README.md). When adding an entry, follow the [FLT workflow](.github/workflows/flt.yml) or the [Erdős #796 workflow](.github/workflows/erdos796.yml).

- Scope pushes and pull requests to the problem’s sources, build inputs and workflow file. Allow manual runs. Keep unrelated projects independent.
- Build from a clean checkout with pinned dependencies. Check the statement, axioms and proof dependencies. Include any project-specific checks such as certificate tests or independent replay. A failed check must fail the workflow.
- Link the workflow’s `badge.svg?branch=main` image to its Actions page under the problem heading. Document the commands that reproduce the checks locally.

<details>
<summary>Copyable entry outline</summary>

```markdown
## StableProblemID

Catalogue no. N.

**Problem title**

### Question and scope

Give the source, its date or revision, the original statement and prior results.
Credit the mathematical argument and any earlier formalization.

### The formal question

State the objects, quantifiers, assumptions and boundary conventions.
Explain the correspondence and identify any gap between the two questions.

### Results

Link each mathematical claim to its fully qualified Lean declaration.
State which claims remain conjectural or depend on an unverified computation.

### Verification and provenance

Record the toolchain, dependency lock, command, revision and audit output.
Document extra axioms, placeholders or native evaluation if present.
Link external checks, contributors, AI assistance and the dated history entry.
```

</details>
