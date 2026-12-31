# 26Jyoyakesshyo ｜ 2026年 除夜 決勝 全6問

[![26Jyoyakesshyo](https://github.com/Masahiro705/lean-problems/actions/workflows/26jyoyakesshyo.yml/badge.svg?branch=main)](https://github.com/Masahiro705/lean-problems/actions/workflows/26jyoyakesshyo.yml)

[問題の参照先（@1468_math の投稿）](https://x.com/1468_math/status/2138575897838121407) · [6問の一括インポート](Jyoya.lean) · [定理文の照合](Audit.lean)

| 問 | 結論 | Lean の主定理 |
|---|---|---|
| 1 | $M=t(t+1)$（$t$ は正の整数） | [`Jyoya.Problem1.solution`](Jyoya/Problem1.lean) |
| 2 | 最小回数は $n-\gcd(n,k)$ | [`Jyoya.Problem2.solution`](Jyoya/Problem2.lean) |
| 3 | 作図の存在・一意性と $\angle AHD=\angle AID$ | [`Jyoya.Problem3.full`](Jyoya/Problem3.lean) |
| 4 | $f(x)=1/x$ のみ | [`Jyoya.Problem4.solution`](Jyoya/Problem4.lean) |
| 5 | $(p,q)=(17,3)$ のみ | [`Jyoya.Problem5.solution`](Jyoya/Problem5.lean) |
| 6 | 総和は $(4n+1)2^{n-1}$ | [`Jyoya.Problem6.solution`](Jyoya/Problem6.lean) |

## 第1問　平方数の約数

正の整数 $M$ のうち、$M^2$ が $M<d\le M+\sqrt M+1$ を満たす約数 $d$ をもつものをすべて求める。

[証明](Jyoya/Problem1.lean)では $d=M+t+1$ と書く。$d$ は $(t+1)^2$ を割り、上限から $(t+1)^2<2d$ なので $d=(t+1)^2$ となる。逆向きもこの約数を明示して示す。

[整数版](Jyoya/Semantics/Divisors.lean)の `solution_integer` は $M,d,t$ を整数で量化し、すべての正値条件を明示する。`upper_iff` は $d>M$ の下で上端条件が $(d-M-1)^2\le M$ と同値であることを示す。

## 第2問　円周上の集合の操作

$1\le k<n$ とする。円周上に順に並ぶ $1,\ldots,n$ のうち、$i$ から始まる連続した $k$ 個を $S_i$ とする。相異なる $i,j$ に対して

$$
(S_i,S_j)\longmapsto (S_i\cap S_j,\ S_i\cup S_j)
$$

と同時に置き換える。どの2集合も包含関係で比較できるようにするための最小操作回数を求める。

[証明](Jyoya/Problem2.lean)では番号を1つずらして `ZMod n` で表す。`Plays` は異なる2行を選ぶ操作の列で、長さを正確に記録する。`lowerBound` は列の重み付き和から下界を与え、`upperBound` は巡回区間をつなぐ操作列の存在を示す。主定理は達成可能な回数の集合に対する `IsLeast` である。

[原文の番号によるモデル](Jyoya/Semantics/Cyclic.lean)では $n$ の次を $1$ と定め、両方の代入で操作前の集合を読む。`trace_iff` と `attainable_eq` により、操作列の長さごとに到達可能性が一致する。`minimum_int` は $n,k$ と最小値を整数で表す。

## 第3問　内心と垂線の足

$AB<AC$ である三角形 $ABC$ の内心を $I$、内接円と辺 $BC$ の接点を $D$ とする。直線 $AD,AI$ と外接円の $A$ 以外の交点をそれぞれ $X,M$ とする。直線 $MX$ と $BC$ の交点を $Y$、$A$ から直線 $IY$ への垂線の足を $H$ とするとき、$\angle AHD=\angle AID$ を示す。

![三角形ABCと内接円・外接円。等しい2つの角を橙色で示す。](Problem3.svg)

[最終定理 `Jyoya.Problem3.full`](Jyoya/Problem3.lean) では、任意の実2次元ユークリッド・アフィン平面で、3点 $A,B,C$ が非共線であることと $AB<AC$ だけを仮定する。これらの点から三角形 `T` を作り、次を証明する。

```lean
(∃! d, Given T d) ∧ (∀ d, Given T d → Result A B C d)
```

`Drawing` には内接円、外接円と $I,D,X,M,Y,H$ が入る。`Given` は内接円の中心が三角形の内部にあり3辺の直線に接すること、外接円が3頂点を通ること、各点の所属と垂直条件を指定する。$D$ は線分 $BC$ 上、$Y$ は直線 $BC$ 上とする。角の等式も、作図の一意性も、$Y$ の位置の順序もこの条件には含めない。

| 証明の段階 | 内容 |
|---|---|
| [中心と円](Jyoya/ThreeCenters.lean) | 内部の点から3辺の直線までの等距離条件と、閉線分までの等距離条件の双方で内心を特徴付け、内接円と外接円の一意性を示す。 |
| [座標変換](Jyoya/ThreeFrame.lean)・[垂線の足](Jyoya/ThreeIncidence.lean) | 直線と円への所属を座標と双方向に対応させ、所属と内積による条件から直交射影との一致と $H$ の一意性を示す。 |
| [割線の計算](Jyoya/ThreeSecants.lean)・[構成](Jyoya/ThreeGeometry.lean) | $X,M$ がそれぞれ一意に存在し、$X\ne M$ となり、$MX$ と $BC$ の交点 $Y$ も一意に存在する。`drawing_unique` で作図全体の一意性を得る。 |
| [角の計算](Jyoya/ThreeCore.lean)・[結論](Jyoya/Problem3.lean) | `Result` は $Y,B,D,C$ がこの順に並ぶこと、直線と角に必要な非退化条件、$\pi/2<\angle AHD=\angle AID<\pi$ を含む。 |

したがって $Y$ を線分 $BC$ 上に取る解釈では作図ができない（`no_segment_intersection`）。既に作図した点から角の等式を導く [`Jyoya.Problem3.solution`](Jyoya/ThreeGeometry.lean) も利用できる。監査版の名前 `Jyoya.Problem3.Audit.full` は最終定理を呼び出す。[実平面の例](Jyoya/Semantics/PlaneExample.lean)では $A=(0,0), B=(3,0), C=(0,4)$ に `full` を適用する。

## 第4問　正の実数上の関数方程式

正の実数から正の実数への関数 $f$ で、すべての $x,y>0$ に対して

$$
f\left(f(x)+\frac{y}{x}\right)+f\left(f(x)+\frac{1}{xy}\right)
=\frac{f(f(xy))}{y}
$$

を満たすものをすべて求める。

[主定理](Jyoya/Problem4.lean)は `PosReal := {x : ℝ // 0 < x}` 上での同値命題である。途中で $f(f(t))=f(f(1))t$ を導き、全射性と狭義単調減少性を示す。$f(x)-1/x$ が $x$ を2倍にしても変わらないことから結論を得る。連続性や単調性は仮定しない。

[実数演算による定式化](Jyoya/Semantics/Positive.lean)では、各引数の正値性を確かめてから $f$ を適用する。`solution_exact` は関数としての等式を、`unique_solution` は正の実数上での解の存在と一意性を与える。

## 第5問　素数の組

$$
\frac{9^p-1}{p^2-32q^2}
$$

が正の整数になる素数の組 $(p,q)$ をすべて求める。

[証明](Jyoya/Problem5.lean)では分数を有理数として扱い、分母 $N$ の正値性を導く。$N>1$ なら各素因数を法とする $9$ の位数から $N$ が素数だと分かる。平方剰余の相互法則を使い、$N=1$ の場合と合わせて $N\equiv1\pmod 3$ と $p\mid N-1$ を得る。これより $q=3$、続いて $p=17$ が従う。

[整数の整除による定式化](Jyoya/Semantics/Primes.lean)では、$q>0$ なら分母がゼロにならないことを独立に示す。`quotient_iff` は $p>0$ の下で、商が正の整数であることと、分母が正で分子を割り切ることとの同値を示す。

## 第6問　多項式の根の平方和

正の整数 $n$ に対し、複素数係数の $n$ 次多項式で $P(x^2-2)=P(x)P(-x)$ を満たすものを考える。根を重複度込みで $a_1,\ldots,a_n$ として、$S(P)=\sum_{k=1}^n a_k^2$ の全解にわたる総和を求める。

[多項式と不変多重集合の全単射](Jyoya/SixPoly.lean)を作り、[多重集合の数え上げ](Jyoya/SixCount.lean)を適用する。[主定理](Jyoya/Problem6.lean)は解を過不足なく集めた `Finset ℂ[X]` の存在と、次の2式を同時に示す。

$$
\#\{P\}=2^n,\qquad \sum_P S(P)=(4n+1)2^{n-1}.
$$

各多項式は1回ずつ数える。個々の多項式では `Polynomial.roots` が重複度を保ち、`S_eq_sum` が添字による和との一致を示す。

[`Jyoya.Audit6.audit`](Jyoya/Semantics/Polynomials.lean) は次数を係数で、恒等式をすべての複素数への代入で表す。$(X-z)^k\mid P$ を使って重複度を指定し、根の列挙が存在して、どの列挙でも同じ総和になることを証明する。`distinct_total` により $n=2$ では重複度込みの総和は $18$、異なる根だけを足した総和は $13$ と分かる。

## ビルドと検証

Lean 4.33.1 を使用する。直接依存は [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) のみで、推移的依存も [lake-manifest.json](lake-manifest.json) に固定している。

```sh
cd 26Jyoyakesshyo
lake exe cache get $(find Jyoya -name '*.lean' -exec awk '/^import Mathlib\./ {print $2}' {} + | sort -u)
bash audit.sh local
```

個別に確認する場合は、たとえば `lake build +Jyoya.Problem3` を実行する。

- [Audit.lean](Audit.lean) は原文に対応する定理文を再掲し、第3問では `Given` と `Result` の条件も展開する。最初の6件が最終定理で、公開補題も含めた全92件に `#print axioms` を実行する。
- [Reachability.lean](scripts/Reachability.lean) は各ソースの `.ilean` 索引と読み込んだ宣言を照合し、公開定理の登録漏れを検出する。型と証明本体から非公開宣言と依存ライブラリまで再帰的に調べ、許可する公理を `propext`、`Classical.choice`、`Quot.sound` に限定する。
- 依存関係の検査には、作図の存在・一意性が角の等式の証明を使わないことと、`full` が作図と角の両方の証明を使うことを含めている。
- [専用 CI](../.github/workflows/26jyoyakesshyo.yml) は空の `.lake` から始め、依存先のリビジョンを検査する。Linux 版 `con-leche` に公開定理全件を渡し、対象件数と `--verified` での受理を確認する。CI と同じバイナリを PATH に置けば `bash audit.sh all` で再現できる。ログは `.lake/jyoya-audit/` に出力する。

問題の参照先は冒頭の投稿。定理文は提供された日本語の6問に基づく。Lean コード、解説、図は AI 支援により作成した。
