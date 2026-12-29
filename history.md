# History

[Home](README.md) · [Problem catalogue](PROBLEM.md)

Dates use Japan Standard Time. Each entry links to the version it describes. Corrections identify the affected result and retain a link to the earlier version.

## December 30, 2026

### [Erdős #796](PROBLEM.md#erdos796) · The cofactor constant

**Attainment and exact approximation**

An infinite compatible family attains $\Gamma$. Every finite prefix of one such family occurs in optimal solutions at arbitrarily large cutoffs. In any maximizing family, the sizes of successive fibres stay the same or increase by one, and the excess takes every nonnegative integer value.

The finite optima $L_J$ give a series with nonnegative rational terms. After $n^6$ terms the error is at most $6/n+9/(2n^2)+1/n^3$. This specifies the real number to arbitrary precision by finite operations. The exhaustive algorithm remains too large for high-precision evaluation.

[Attainment proof](https://github.com/Masahiro705/lean-problems/blob/6a65592aa19ce75b66862769bbccf302654b4d1b/Erdos796/Gamma796/Attain.lean) · [Series and uniqueness](https://github.com/Masahiro705/lean-problems/blob/6a65592aa19ce75b66862769bbccf302654b4d1b/Erdos796/Gamma796/Series.lean) · [31 axiom reports](Erdos796/VERIFICATION.md) · [Build and tests](https://github.com/Masahiro705/lean-problems/actions/runs/52570081566)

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
