# History

[Home](README.md) · [Problem catalogue](PROBLEM.md)

Dates use Japan Standard Time. Each entry links to the version it describes. Corrections identify the affected result and retain a link to the earlier version.

## January 2, 2027

### [AntiInductiveDice](PROBLEM.md#antiinductivedice) · All positive roll counts

A wins more often than B exactly at four rolls, with exact integer counts of outcomes. A checked convolution covers 1–31, and a direct Fourier integral with Bernstein certificates and a Gaussian moment bound covers all n≥32 independently of the earlier Edgeworth method. Shift-and-add convolution is provably equal to the reference; paired Lean timings improve from 60.10 ms to 17.68 ms at n=31, and from 3.225 s to 0.412 s at n=128. All 84 named roots admit independent replay. [First addition](https://github.com/Masahiro705/lean-problems/commit/43eeb10cf4d305b637957acece3ba1d4e90e3372) · [Verification and measurements](AntiInductiveDice/VERIFICATION.md).


## January 1, 2027

### [Erdős #796](PROBLEM.md#erdos796) · Certified clique-envelope optimizer

Replaced the executable finite approximation with the [parent-pool optimizer](Erdos796/Gamma796/EnvelopePrimes.lean), proving equality to the original finite optimum at every cutoff. The [search proof](Erdos796/Gamma796/EnvelopeSearch.lean) certifies that pruning cannot exclude a better compatible family; isolated primes are forced and the bit-set pair checker is complete. The existing rational approximation theorem retains its statement. [Proof and paired benchmark](Erdos796/ENVELOPE-JA.md).


### [Finite circles](PROBLEM.md#finitecircle) · Complete unbased homotopy classification

The integer-lift proof identifies the exact classes of monotone maps between alternating crowns, including isolated saturated maps. A constructive defect descent supplies the comparison chain for equal strict winding, and Stong's comparison criterion is proved directly against Mathlib's continuous-map homotopy. An explicit bijection counts the classes. Beat-point removal and edge insertion transfer the theorem to arbitrary finite spaces with crown cores, including odd sizes; actual homotopy equivalences suffice even outside finite T₀ spaces. All 132 public theorem roots pass the axiom audit and independent con-leche replay (14,558 declarations).

[Proof](FiniteCircle/FiniteCircle/Endpoints.lean) · [Proof notes](FiniteCircle/PROOF-JA.md) · [Appendix](FiniteCircle/APPENDIX.md) · [Verification](FiniteCircle/VERIFICATION.md)


### [TriangleData](PROBLEM.md#triangledata) · Euclidean realization and congruence

Extended the [main theorem](TriangleData/TriangleData.lean) to six equivalent conditions. The [new argument](TriangleData/TriangleData/WeakTriangle.lean) combines the sine ratios, a symmetric quadratic equality and the three weak triangle inequalities to recover all three cosine equations. The [audit](TriangleData/VERIFICATION.md) checks the new direction independently of the previous results.

Added the [five-way characterization](https://github.com/Masahiro705/lean-problems/blob/d0e3ffe5dc58fcba7bbe76386b668e213f5d170c/TriangleData/TriangleData.lean), a construction from six independent real inputs and a proof of uniqueness in the quotient by labelled plane isometries. The [counterexamples](TriangleData/TriangleData/Analytic.lean) exhibit the role of the angle sum. The [verification record](TriangleData/VERIFICATION.md) covers the exclusion of existing triangle laws, axiom reports and independent replay.

### [GaussFourth](PROBLEM.md#gaussfourth) · Signed Gauss sums and the finite-prime product

Added [Gauss’s fourth proof §§32–33](GaussFourth/GaussFourth/Product.lean) with the full finite-prime theorem and the ordinary two-prime specialization. The [appendix](GaussFourth/APPENDIX.md) identifies the reused exact-phase and square-fiber mathematics and newly proved CRT factorization and product comparison. The [verification record](GaussFourth/VERIFICATION.md) checks statement, axiom and dependency closure and independent replay, including the original example N=1155.

## December 31, 2026

### [26Jyoyakesshyo](PROBLEM.md#26jyoyakesshyo) · Six final-round problems

Promoted [`Jyoya.Problem3.full`](26Jyoyakesshyo/Jyoya/Problem3.lean) to the final theorem. It constructs both circles and all six points uniquely. The [original conditional theorem](https://github.com/Masahiro705/lean-problems/blob/f6de1a8d1adfcfa30219ea4ba8d163e6c9d05d71/26Jyoyakesshyo/Jyoya/Problem3.lean) remains available as `Jyoya.Problem3.solution`. Integrated [the other equivalences and examples](26Jyoyakesshyo/Jyoya/Semantics/) and expanded the [audit](26Jyoyakesshyo/Audit.lean) and independent replay to all public theorems.

Added the [six proofs](26Jyoyakesshyo/Jyoya.lean), [Japanese statements and diagram](26Jyoyakesshyo/README.md) and [dedicated verification workflow](.github/workflows/26jyoyakesshyo.yml). The [source post](https://x.com/1468_math/status/2138575897838121407) is linked from both READMEs.

### [Erdos796](PROBLEM.md#erdos796) · A certified rational approximation of the full constant

The [Mertens identity](Erdos796/Erdos796/MertensIdentity.lean) identifies the Meissel–Mertens constant with a convergent Euler-factor correction to Euler's constant. [Kernel-checked rational bounds](Erdos796/Erdos796/MertensCertified.lean) give $0.261<M<0.262$, strengthening the full interval to $1.89495<c<5.137$ without changing the cofactor bounds. [The approximation theorem](Erdos796/Erdos796/ImprovedProof.lean) computes a rational number within $1/t$ of the full constant for each positive integer $t$.

### [Sigma4](PROBLEM.md#sigma4) · Using central counts to predict other rows

The [conditional comparison](Sigma4/S4Lean/Local.lean) and [triple calculation](Sigma4/S4Lean/Triple.lean) replace the [integer-weight proof](https://github.com/Masahiro705/lean-problems/tree/37e1f2e5565818aad40212c335283735e98fd4ee/Sigma4). The new proof uses 551,500 primes. Removing the predictors reverses the integer comparison on this table. The local proof, decoder and verifier now build from this repository and Mathlib.

### [GaussSecond](PROBLEM.md#gausssecond) · From proper classes to the bound on genera

The [class group proof](GaussSecond/CLASSICAL-JA.md) constructs composition on proper classes and counts ambiguous classes for all nonsquare determinants. Both branches of the reciprocity proof now use the bound of art. 261 on complete genus characters. [Two CI jobs](.github/workflows/gauss-second.yml) independently check the class group and descent proofs.

### [GaussSecond](PROBLEM.md#gausssecond) · Reading reciprocity from three forms

The [reconstruction](GaussSecond/RESEARCH.md) formalizes composition, proper equivalence and the passage from a power represented by the principal form to the character restrictions required in art. 262. It proves the signed and product formulations together with the three supplements. The [audit](GaussSecond/VERIFICATION.md) checks the actual transitive dependencies of the proof and independently replays the public theorems.

### [Sigma4](PROBLEM.md#sigma4) · A second-moment proof

[The formalization](https://github.com/Masahiro705/lean-problems/tree/061ae3c6fd55b85c2f55b8491265b03798f67c36/Sigma4/) reuses [magna’s forest and certificate](https://github.com/magna2645/sigma4-noninjectivity/tree/9c7f0b21626408b94371b42453cdb8e48aa37bdc). The [flip identity](https://github.com/Masahiro705/lean-problems/blob/061ae3c6fd55b85c2f55b8491265b03798f67c36/Sigma4/S4Lean/Moment2.lean) and an [integer-weight estimate](https://github.com/Masahiro705/lean-problems/blob/061ae3c6fd55b85c2f55b8491265b03798f67c36/Sigma4/S4Lean/Quadratic.lean) replace the distribution calculation. The [verification record](https://github.com/Masahiro705/lean-problems/blob/061ae3c6fd55b85c2f55b8491265b03798f67c36/Sigma4/VERIFICATION.md) separates independent replay from the compiled evaluation of the input.

## December 30, 2026

### [FLT](PROBLEM.md#flt) · A direct ATG proof

The [Lean project](FLT/) specializes the ATG argument from [FLTspeedrun, proof-lines](https://github.com/AndrewVSutherland2/FLTspeedrun/tree/80ee2f267a0a1feeb003d9f4048b68bd951fedc9/proof-lines) to Fermat’s equation. The proof replaces the common $2^{75}$ bound by thresholds of $2^{70}$, $2^{47}$ and $2^{40}$. A parity argument covers every odd exponent from seven onward. Fifth powers use congruences at 101.

The project separates the [main theorem](FLT/FLT.lean) from [optimality within the chosen parameter family](FLT/FLT/Optimality.lean). The [verification record](FLT/VERIFICATION.md) describes the checks on the reorganized proof.

### [Erdős #796](PROBLEM.md#erdos796) · The complete asymptotic

The limit for $g_3(n)$ and the improved estimate now build together in one checkout. The project includes the remaining 59 modules of Rishikesh Gajjala's argument, a local proof of the quantitative prime number theorem used for semiprimes and the elementary Mertens estimates.

The original estimate $c<15$ becomes

$$
\frac{17}{10}<c=1+M+\Gamma<\frac{27}{5}.
$$

The lower bound on $M$ comes from comparing an Euler product with a harmonic sum. The upper bound uses proper prime powers in the tail beyond the original cutoff. Uniqueness of the limit transfers the approximation theorem for $\Gamma$ to $c-1-M$.

The certificate proof, the original asymptotic and their combination have separate build targets. All three share the exact canonical extension formula. For the 150-index certificate, a coordinate swap removes 88,954 repeated product checks while retaining the diagonal.

[Full proof](https://github.com/Masahiro705/lean-problems/blob/f8f7c7b3a837316befd6d0f0f1035b79d1f57e5c/Erdos796/Erdos796/FullProof.lean) · [Improved proof](https://github.com/Masahiro705/lean-problems/blob/f8f7c7b3a837316befd6d0f0f1035b79d1f57e5c/Erdos796/Erdos796/ImprovedProof.lean) · [Three builds and axiom audits](https://github.com/Masahiro705/lean-problems/actions/runs/52576959661)

### [Erdős #796](PROBLEM.md#erdos796) · The cofactor constant

**Attainment and exact approximation**

An infinite compatible family attains $\Gamma$. Every finite prefix of one such family occurs in optimal solutions at arbitrarily large cutoffs. In any maximizing family, the sizes of successive fibres stay the same or increase by one, and the excess takes every nonnegative integer value.

The finite optima $L_J$ give a series with nonnegative rational terms. After $n^6$ terms the error is at most $6/n+9/(2n^2)+1/n^3$. This specifies the real number to arbitrary precision by finite operations. The exhaustive algorithm remains too large for high-precision evaluation.

[Attainment proof](https://github.com/Masahiro705/lean-problems/blob/6a65592aa19ce75b66862769bbccf302654b4d1b/Erdos796/Gamma796/Attain.lean) · [Series and uniqueness](https://github.com/Masahiro705/lean-problems/blob/6a65592aa19ce75b66862769bbccf302654b4d1b/Erdos796/Gamma796/Series.lean) · [31 axiom reports](https://github.com/Masahiro705/lean-problems/blob/c9fbe7e6386d576fdccaedf92dd46fc4ceb08c54/Erdos796/VERIFICATION.md) · [Build and tests](https://github.com/Masahiro705/lean-problems/actions/runs/52570081566)

**Improved bounds**

The 150-index search produced a compatible family described by 15 parent sets. Replacing 1 by two fresh prime squares at index $157^2$ improved its value by at least $1/157^2$. For the upper bound, three multiplicative covers control the first 729 terms and an integral bounds the remaining tail. The resulting interval is

$$
\frac{99669818685162109}{157219998774599250}
< \Gamma < \frac{31}{8}.
$$

[Proof snapshot](https://github.com/Masahiro705/lean-problems/tree/68488fe23808d008f46d466d7542bec303317eca/Erdos796) · [Certificate data](Erdos796/search/J150.json) · [22 axiom reports and five Python tests](https://github.com/Masahiro705/lean-problems/actions/runs/52569157353)

**First verified interval**

The first successful Lean 4.37.1 build established $283/700\le\Gamma<24/5$. A general checker reduces finite compatibility to a test on the support of each product. The same release showed that finite canonical optima approach $\Gamma$ but never attain it.

[Proof snapshot](https://github.com/Masahiro705/lean-problems/tree/a9f047090cbee0042481281b0d9b0564f9fb3d0e/Erdos796) · [Verification](https://github.com/Masahiro705/lean-problems/actions/runs/52568310827)

**Port and correction**

The project began with the 16 modules needed for $\Gamma$ from [Gajjala's 75-module development](https://github.com/rishigajjala/erdos-796-lean/tree/37f72e245ffec2bc31326d2388547f05ab02f13c). Its original interval was $4/15\le\Gamma<13$. The first port failed to build because the strong-induction alternative in `SidonCardBound` had changed names. The next revision updated that proof and adopted Lean's module system. The mathematical statement was unchanged.

[Initial build log](https://github.com/Masahiro705/lean-problems/actions/runs/52567659731) · [Correction](https://github.com/Masahiro705/lean-problems/compare/83ecc53e80e37006253a789584a72d83f533325e...a9f047090cbee0042481281b0d9b0564f9fb3d0e)

## December 29, 2026

**Collection established**

The first edition set out how to record the original question, the mathematical claim and the evidence for its Lean formalization.

[Original introduction](https://github.com/Masahiro705/lean-problems/blob/230b71a6f7ceeb4daa6aa208d3da5906e1af0a84/README.md) · [Original entry outline](https://github.com/Masahiro705/lean-problems/blob/66895217e3c9fec7cac40b0a8c39fcacaa53a7eb/PROBLEM.md)
