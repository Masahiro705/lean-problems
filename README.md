# Lean Problems

[Problem catalogue](PROBLEM.md) · [History](history.md) · [Builds and audits](https://github.com/Masahiro705/lean-problems/actions)

This collection follows mathematical problems through successive proofs, computations and revisions in Lean 4. Each entry identifies the exact statement checked, the earlier work it uses and the questions that remain.

## January 2, 2027

### [Rubik's Cube · Two-generator groups](RubikRU/)

[![RubikRU](https://github.com/Masahiro705/lean-problems/actions/workflows/rubik-ru.yml/badge.svg?branch=main)](https://github.com/Masahiro705/lean-problems/actions/workflows/rubik-ru.yml)

Only R and U are allowed in a fixed frame. The 2×2×2 group has exactly 29,160 states, is the semidirect product (ℤ/3ℤ)^5 ⋊ S₅, and has exact diameters 17 quarter turns or 14 face turns. The 3×3×3 group has order 73,483,200, with matching corner/edge permutation parity. Both structural generation and exact shortest-word certificates are verified.

[Theorems](RubikRU/README.md) · [Japanese derivation](RubikRU/PROOF-JA.md) · [Verification](RubikRU/VERIFICATION.md) · [Catalogue](PROBLEM.md#rubikru)

### [Anti-inductive dice · Exactly four rolls](AntiInductiveDice/)

[![AntiInductiveDice](https://github.com/Masahiro705/lean-problems/actions/workflows/anti-inductive-dice.yml/badge.svg?branch=main)](https://github.com/Masahiro705/lean-problems/actions/workflows/anti-inductive-dice.yml)

Two fair dice with faces A=(1,1,4,4,5,6), B=(0,1,2,6,6,6) are rolled independently n times each. A has the larger probability of winning exactly at n=4. B has the larger probability at every other positive n. Exact convolution covers n≤31, and a direct Fourier bound covers all n≥32.

[Theorem](AntiInductiveDice/AntiInductiveDice/Result.lean) · [Japanese derivation](AntiInductiveDice/PROOF-JA.md) · [Verification](AntiInductiveDice/VERIFICATION.md) · [Catalogue](PROBLEM.md#antiinductivedice)

## January 1, 2027

### [Finite circles · Homotopy classes of maps](FiniteCircle/)

[![FiniteCircle](https://github.com/Masahiro705/lean-problems/actions/workflows/finite-circle.yml/badge.svg?branch=main)](https://github.com/Masahiro705/lean-problems/actions/workflows/finite-circle.yml)

For the alternating finite circles of sizes $2m,2n$, winding $k$ gives one class if $|k|n<m$, no map if $|k|n>m$, and $n$ distinct isolated maps when $|k|n=m$. Thus there are $2\lfloor m/n\rfloor+1$ homotopy classes unless $n\mid m$, when there are $2(m/n)-1+2n$. The proof constructs actual comparison chains and relates them to ordinary continuous-map homotopy. Beat-point insertions and removals extend the classification to spaces of arbitrary size, including odd sizes, with crown homotopy cores.

[Main theorem](FiniteCircle/FiniteCircle/Endpoints.lean) · [Count](FiniteCircle/FiniteCircle/Cardinality.lean) · [Japanese proof](FiniteCircle/PROOF-JA.md) · [Verification](FiniteCircle/VERIFICATION.md) · [Catalogue](PROBLEM.md#finitecircle)

### [Euclidean triangles · Side and angle data](TriangleData/)

[![TriangleData](https://github.com/Masahiro705/lean-problems/actions/workflows/triangle-data.yml/badge.svg?branch=main)](https://github.com/Masahiro705/lean-problems/actions/workflows/triangle-data.yml)

Which six numbers are the sides and angles of a triangle? Six equivalent geometric and numerical conditions characterize existence. Under the sine ratios and the symmetric quadratic equality, the three weak triangle inequalities are equivalent to the angle sum. The proof constructs the triangle and proves uniqueness of both its congruence class and the plane isometry matching any two labelled realizations. The exact extension determines rational coordinate realizability, constructs a positively oriented representative, and checks rational sides and angle cosines by integer arithmetic alone. [LP-003](TriangleData/EXACT-JA.md).

[Theorem](TriangleData/TriangleData.lean) · [Proof in Japanese](TriangleData/PROOF-JA.md) · [Verification](TriangleData/VERIFICATION.md) · [Catalogue](PROBLEM.md#triangledata)

### [Quadratic reciprocity · Gauss’s fourth proof](GaussFourth/)

[![GaussFourth](https://github.com/Masahiro705/lean-problems/actions/workflows/gauss-fourth.yml/badge.svg?branch=main)](https://github.com/Masahiro705/lean-problems/actions/workflows/gauss-fourth.yml)

Gauss's original §32 compares the exact phases for an arbitrary product N of distinct odd primes. The product of the Legendre symbols $(N/p\mid p)$ is $(-1)^{m(m-1)/2}$, where $m$ counts primes congruent to three modulo four. The two-prime case §33 yields quadratic reciprocity. The proof uses twisted CRT factorization and the signed complex Gauss-sum evaluation, independently of prior reciprocity theorems.

[Proof](GaussFourth/GaussFourth/Product.lean) · [Japanese proof notes](GaussFourth/RESEARCH-JA.md) · [Appendix: previous Lean implementations](GaussFourth/APPENDIX.md) · [Verification](GaussFourth/VERIFICATION.md) · [Catalogue](PROBLEM.md#gaussfourth)

## December 31, 2026

### [2026 Joya finals · Six problems](26Jyoyakesshyo/)

[![26Jyoyakesshyo](https://github.com/Masahiro705/lean-problems/actions/workflows/26jyoyakesshyo.yml/badge.svg?branch=main)](https://github.com/Masahiro705/lean-problems/actions/workflows/26jyoyakesshyo.yml)

[Source post by @1468_math](https://x.com/1468_math/status/2138575897838121407) · [Japanese statements, answers and diagram](26Jyoyakesshyo/README.md) · [Lean statements](26Jyoyakesshyo/Audit.lean) · [Catalogue](PROBLEM.md#26jyoyakesshyo)

The six proofs include a sharp bound of $n-\gcd(n,k)$ operations for cyclic intervals, a unique geometric construction and angle identity in a Euclidean plane and a sum over all $2^n$ degree-$n$ polynomial solutions.

[`Jyoya.Problem3.full`](26Jyoyakesshyo/Jyoya/Problem3.lean) starts from noncollinear vertices with $AB<AC$. The [additional proofs](26Jyoyakesshyo/Jyoya/Semantics/) check the alternate formulations of the other five problems and instantiate the geometry on the real plane.

### [Quadratic reciprocity · Gauss’s second proof](GaussSecond/)

[![GaussSecond](https://github.com/Masahiro705/lean-problems/actions/workflows/gauss-second.yml/badge.svg?branch=main)](https://github.com/Masahiro705/lean-problems/actions/workflows/gauss-second.yml)

For distinct odd primes, the two Legendre symbols disagree exactly when both primes are congruent to three modulo four. The class group proof counts ambiguous classes for every nonsquare determinant and applies Gauss’s bound on genera in art. 261. A second implementation uses descent on prime powers. Each has its own dependency audit and independent replay.

[Statement](PROBLEM.md#gausssecond) · [Class group](GaussSecond/GaussSecond/Classical/Law.lean) · [Descent](GaussSecond/GaussSecond/Reciprocity.lean) · [Verification](GaussSecond/VERIFICATION.md) · [Proof in Japanese](GaussSecond/CLASSICAL-JA.md)

### [Fourth-power divisor sums · Non-injectivity](Sigma4/)

[![Sigma4](https://github.com/Masahiro705/lean-problems/actions/workflows/sigma4.yml/badge.svg?branch=main)](https://github.com/Masahiro705/lean-problems/actions/workflows/sigma4.yml)

There exist distinct positive integers $m,n$ with $\sum_{d\mid m}d^4=\sum_{d\mid n}d^4$. The certificate uses 551,500 primes. Majority signs from central triples predict the remaining counts in a local diagonal ATG comparison. All source modules are included. The implication for the embedded arrays admits independent replay. One native evaluation is also checked numerically in Python.

[Statement](PROBLEM.md#sigma4) · [Lean theorem](Sigma4/Sigma4.lean) · [Verification](Sigma4/VERIFICATION.md) · [Proof in Japanese](Sigma4/RESEARCH.md)

## December 30, 2026

### [Fermat’s Last Theorem · Arithmetic tensor geometry](FLT/)

[![FLT](https://github.com/Masahiro705/lean-problems/actions/workflows/flt.yml/badge.svg?branch=main)](https://github.com/Masahiro705/lean-problems/actions/workflows/flt.yml)

The [proof](FLT/FLT.lean) establishes Mathlib’s `FermatLastTheorem` for every natural exponent $n\ge 3$. Its tensor and spectral arguments live in this repository. For odd exponents at least seven, a sharper height estimate when the right-hand base is even lets one parity argument cover the full range. For fifth powers, a single auxiliary prime, 101, suffices.

[Statement](PROBLEM.md#flt) · [Build and audit](FLT/README.md#build) · [Verification](FLT/VERIFICATION.md) · [Proof notes in Japanese](FLT/RESEARCH.md)

### [Erdős #796 · Multiplicative representations](Erdos796/)

[![Lean 4.37.1](https://github.com/Masahiro705/lean-problems/actions/workflows/erdos796.yml/badge.svg?branch=main)](https://github.com/Masahiro705/lean-problems/actions/workflows/erdos796.yml)

Let $g_3(n)$ be the largest size of a subset of $\{1,\ldots,n\}$ in which every integer has at most two factorizations $ab$ with $a<b$. This project proves the corrected second-order asymptotic and gives an explicit interval for its unique constant.

$$
g_3(n)=\frac{n\log\log n}{\log n}+(c+o(1))\frac{n}{\log n},
\qquad \frac{189495}{100000}<c<\frac{5137}{1000}.
$$

The [full proof](Erdos796/Erdos796/FullProof.lean) ports Rishikesh Gajjala's argument to Lean 4.37.1. It identifies $c=1+M+\Gamma$, where $M$ is the Meissel–Mertens constant. The [strengthened proof](Erdos796/Erdos796/ImprovedProof.lean) combines new bounds for both terms.

$$
\frac{261}{1000}<M<\frac{262}{1000},
\qquad
\frac{99669818685162109}{157219998774599250}
< \Gamma < \frac{31}{8}.
$$

Every finite certificate for $\Gamma$ can be improved, yet an infinite compatible family attains the optimum. A series of computable rational terms determines $\Gamma$ with a proved error bound. The [certified Mertens series](Erdos796/Erdos796/MertensCertified.lean) now also makes $c$ itself rationally approximable to any prescribed positive accuracy; a [certified clique-envelope optimizer](Erdos796/ENVELOPE-JA.md) substantially accelerates small finite cutoffs; efficient high-precision evaluation remains open.

[Mathematical statement](PROBLEM.md#erdos796) · [Bounds on Γ](Erdos796/Gamma796/Bounds.lean) · [Verification record](Erdos796/VERIFICATION.md) · [Proof notes in Japanese](Erdos796/RESEARCH.md) · [Search data](Erdos796/search/) · [Version history](history.md)

## Reproduce the results

Each problem has its own GitHub Actions workflow and a badge showing its most recent result on `main`. Click a badge to inspect the runs. The [entry guide](PROBLEM.md#recording-an-entry) explains how to add a problem.

### 2026 Joya finals

Run the [local checks](26Jyoyakesshyo/README.md) from the repository root. Use `bash audit.sh all` with the [pinned Linux checker](.github/workflows/26jyoyakesshyo.yml) for independent replay.

```sh
cd 26Jyoyakesshyo
lake exe cache get $(find Jyoya -name '*.lean' -exec awk '/^import Mathlib\./ {print $2}' {} + | sort -u)
bash audit.sh local
```

### Quadratic reciprocity

Run the following after installing the [pinned independent checker](GaussSecond/README.md#build) on the executable search path.

```sh
cd GaussSecond
lake exe cache get
bash audit.sh --classical --replay
bash audit.sh --replay
```

### Fourth-power divisor sums

For [Sigma4](Sigma4/), install the [build tools](Sigma4/README.md#build) and run the following commands. Use `theory` in place of `full` to omit the large table evaluation.

```sh
cd Sigma4
lake exe cache get $(awk '/^(public )?(meta )?import Mathlib\./ {print $NF}' S4Lean/*.lean | sort -u)
lake env bash audit.sh full
```

### Fermat’s Last Theorem

For [Fermat’s Last Theorem](FLT/), run the following from the repository root.

```sh
cd FLT
lake exe cache get
bash audit.sh --replay
```

### Erdős #796

With [elan](https://github.com/leanprover/elan) and Python 3.10 or later installed, run these commands from the repository root.

```sh
cd Erdos796
lake exe cache get
bash audit.sh --replay
```

To build one result, use `lake build Gamma796`, `lake build Erdos796.FullProof` or `lake build Erdos796.ImprovedProof`. The [project guide](Erdos796/README.md) lists the matching audit commands. CI builds each target on its own runner and replays its audited declarations with `con-leche`. The pinned Mathlib dependency and its own dependencies are the only external Lean packages needed.

## Reading the collection

The [catalogue](PROBLEM.md) separates the original question from the claim made here. A computation can suggest a candidate, a Lean theorem can certify its value, and a separate argument may still be needed for optimality. The [history](history.md) records changes to those claims and links to earlier versions, including corrections.

Source credits appear with each entry. The work here uses AI assistance for research, code and exposition. A successful build establishes a formal statement under its recorded assumptions. Priority and interpretation require separate mathematical review.
