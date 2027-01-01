# Euclidean triangles from side and angle data

[Main theorem](TriangleData.lean) · [Proof in Japanese](PROOF-JA.md) · [Verification](VERIFICATION.md) · [Exact statement checks](Audit.lean)

Choose six **independent** real numbers $a,b,c>0$ and $A,B,C\in(0,\pi)$. The angle sum, triangle inequalities and existence of geometric points are not assumptions. [`TriangleData.full`](TriangleData.lean) proves that the following six conditions are equivalent and proves uniqueness of the isometry between any two realizations.

1. There are noncollinear $X,Y,Z\in\mathbb C$ whose distances $YZ,ZX,XY$ are $a,b,c$ and whose unoriented angles at $X,Y,Z$ are $A,B,C$.
2. $A+B+C=\pi$ and $a/\sin A=b/\sin B=c/\sin C$.
3. $a=b\cos C+c\cos B$ and its two cyclic shifts.
4. $a^2=b^2+c^2-2bc\cos A$ and its two cyclic shifts.
5. $A+B+C=\pi$ and the symmetric equality $Q$ below.
6. The sine ratios from item 2, the equality $Q$ and the **weak** inequalities $a\le b+c$, $b\le c+a$, $c\le a+b$.

$$
Q\colon\quad a^2+b^2+c^2=2(bc\cos A+ca\cos B+ab\cos C).
$$

Item 6 needs no angle-sum premise. Under the sine ratios and $Q$, the three weak inequalities are equivalent to $A+B+C=\pi$ (`sum_iff_weak`). Even if the input permits equality, all three inequalities must be strict (`strict_of_sine_quad_weak`). The [direct proof](TriangleData/WeakTriangle.lean) uses the nonnegative Heron product and a strictly positive squared sine term.

Here $\mathbb C$ is the real Euclidean plane. Congruence preserves vertex labels and allows reflections. For the sine law the common value is left unspecified. Its interpretation as a circumdiameter is outside this statement.

```lean
theorem characterization (d : Data) (h : d.Valid) :
    List.TFAE [d.Realizable, d.Sum ∧ d.Sine, d.First, d.Second, d.Sum ∧ d.Quad,
      d.Sine ∧ d.Quad ∧ d.WeakTriangle]

theorem sine_quad_weak_iff_unique_class (d : Data) :
    (d.Valid ∧ d.Sine ∧ d.Quad ∧ d.WeakTriangle) ↔
      ∃! q : Quotient congruence, d.RepresentedBy q
```

The last condition is appended to the [original five tests](https://github.com/Masahiro705/lean-problems/blob/d0e3ffe5dc58fcba7bbe76386b668e213f5d170c/TriangleData/TriangleData.lean), preserving their order. The quotient theorem accepts **arbitrary** real input. The quotient is by global bijective isometries carrying all three labelled vertices to their counterparts. The theorem `unique_isometry` gives a unique such map for any two realizations. The stronger conclusion depends on the ambient plane being two-dimensional.

## Proof map

| File | What it proves |
|---|---|
| [Basic](TriangleData/Basic.lean) | Definitions of the input, five numerical tests and geometric realizations |
| [Analytic](TriangleData/Analytic.lean) | Scalar elimination, recovery of the angle sum, sum of two squares and three counterexamples |
| [WeakTriangle](TriangleData/WeakTriangle.lean) | Recovery of the three cosine equations by a nonsingular linear system, including the boundary case |
| [Geometry](TriangleData/Geometry.lean) | Coordinate expansion, arccos inversion, construction at $0,c,b(\cos A+i\sin A)$ |
| [Nondegenerate](TriangleData/Nondegenerate.lean) | Determinant criterion equivalent to `¬ Collinear ℝ` and automatic domain restrictions |
| [Congruence](TriangleData/Congruence.lean) | Complex normalization, a global isometry and its uniqueness by three distances |
| [Main module](TriangleData.lean) | Six-way equivalence, quotient uniqueness, strict triangle inequalities and the expanded theorem |

## Reproduce on x86-64 Linux

With elan, Git, Python 3, curl, tar and zstd installed, run the following in this directory.

```bash
lean --version
mapfile -t mods < <(awk '/^public import Mathlib\./ {print $3}' TriangleData/*.lean | sort -u)
lake exe cache get "${mods[@]}"
bash scripts/checker.sh
bash audit.sh
```

The checker installer verifies the SHA-256 of the downloaded executable. An existing matching binary can be selected by setting `CON_LECHE` to its absolute path. The [workflow](../.github/workflows/triangle-data.yml) runs the same checks and retains the audit graph and logs.

## Mathematical source

Sin Hitotumatu (一松信), [三角比の基本定理群は同値である](https://www.su-gaku.net/common/same/pdfjs/web/pdf/sankakudouchi.pdf), *学習数学研究紀要* 3–4 (2022), 49–52. [Publisher's page](https://same.su-gaku.net/sankakudouchi). The article compares the three systems and studies the associated quadratic form. The independent-input formulation, realization and quotient statements are part of this AI-assisted Lean development. The audit and replay scripts adapt the repository's [GaussFourth tools](../GaussFourth/scripts/).
