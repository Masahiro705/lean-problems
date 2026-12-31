# 26Jyoyakesshyo ｜ 2026年 除夜 決勝 全6問

[![26Jyoyakesshyo](https://github.com/Masahiro705/lean-problems/actions/workflows/26jyoyakesshyo.yml/badge.svg?branch=main)](https://github.com/Masahiro705/lean-problems/actions/workflows/26jyoyakesshyo.yml)

[問題の参照先（@1468_math の投稿）](https://x.com/1468_math/status/2138575897838121407) · [6問の一括インポート](Jyoya.lean) · [定理文の照合](Audit.lean)

| 問 | 結論 | Lean の主定理 |
|---|---|---|
| 1 | $M=t(t+1)$（$t$ は正の整数） | [`Jyoya.Problem1.solution`](Jyoya/Problem1.lean) |
| 2 | 最小回数は $n-\gcd(n,k)$ | [`Jyoya.Problem2.solution`](Jyoya/Problem2.lean) |
| 3 | $\angle AHD=\angle AID$ | [`Jyoya.Problem3.solution`](Jyoya/Problem3.lean) |
| 4 | $f(x)=1/x$ のみ | [`Jyoya.Problem4.solution`](Jyoya/Problem4.lean) |
| 5 | $(p,q)=(17,3)$ のみ | [`Jyoya.Problem5.solution`](Jyoya/Problem5.lean) |
| 6 | 総和は $(4n+1)2^{n-1}$ | [`Jyoya.Problem6.solution`](Jyoya/Problem6.lean) |

## 第1問　平方数の約数

正の整数 $M$ のうち、$M^2$ が $M<d\le M+\sqrt M+1$ を満たす約数 $d$ をもつものをすべて求める。

[証明](Jyoya/Problem1.lean)では $d=M+t+1$ と書く。$d$ は $(t+1)^2$ を割り、上限から $(t+1)^2<2d$ なので $d=(t+1)^2$ となる。逆向きもこの約数を明示して示す。

## 第2問　円周上の集合の操作

$1\le k<n$ とする。円周上に順に並ぶ $1,\ldots,n$ のうち、$i$ から始まる連続した $k$ 個を $S_i$ とする。相異なる $i,j$ に対して

$$
(S_i,S_j)\longmapsto (S_i\cap S_j,\ S_i\cup S_j)
$$

と同時に置き換える。どの2集合も包含関係で比較できるようにするための最小操作回数を求める。

[証明](Jyoya/Problem2.lean)では番号を1つずらして `ZMod n` で表す。`Plays` は異なる2行を選ぶ操作の列で、長さを正確に記録する。`lowerBound` は列の重み付き和から下界を与え、`upperBound` は巡回区間をつなぐ操作列の存在を示す。主定理は達成可能な回数の集合に対する `IsLeast` である。

## 第3問　内心と垂線の足

$AB<AC$ である三角形 $ABC$ の内心を $I$、内接円と辺 $BC$ の接点を $D$ とする。直線 $AD,AI$ と外接円の $A$ 以外の交点をそれぞれ $X,M$ とする。直線 $MX$ と $BC$ の交点を $Y$、$A$ から直線 $IY$ への垂線の足を $H$ とするとき、$\angle AHD=\angle AID$ を示す。

![三角形ABCと内接円・外接円。等しい2つの角を橙色で示す。](Problem3.svg)

[主定理](Jyoya/Problem3.lean)は任意の実2次元ユークリッド・アフィン平面を扱う。頂点の順は $A,B,C$ で、$I$ は `T.incenter`、$D$ は `T.touchpoint ∅ 0`。$X,M,Y$ は上記の交点条件を満たす点として与え、$H$ を直交射影で指定する。[正規直交基底への変換](Jyoya/ThreeFrame.lean)と[座標計算](Jyoya/ThreeCore.lean)を経て、Mathlib の通常の角の等式を得る。

## 第4問　正の実数上の関数方程式

正の実数から正の実数への関数 $f$ で、すべての $x,y>0$ に対して

$$
f\left(f(x)+\frac{y}{x}\right)+f\left(f(x)+\frac{1}{xy}\right)
=\frac{f(f(xy))}{y}
$$

を満たすものをすべて求める。

[主定理](Jyoya/Problem4.lean)は `PosReal := {x : ℝ // 0 < x}` 上での同値命題である。途中で $f(f(t))=f(f(1))t$ を導き、全射性と狭義単調減少性を示す。$f(x)-1/x$ が $x$ を2倍にしても変わらないことから結論を得る。連続性や単調性は仮定しない。

## 第5問　素数の組

$$
\frac{9^p-1}{p^2-32q^2}
$$

が正の整数になる素数の組 $(p,q)$ をすべて求める。

[証明](Jyoya/Problem5.lean)では分数を有理数として扱い、分母 $N$ の正値性を導く。$N>1$ なら各素因数を法とする $9$ の位数から $N$ が素数だと分かる。平方剰余の相互法則を使い、$N=1$ の場合と合わせて $N\equiv1\pmod 3$ と $p\mid N-1$ を得る。これより $q=3$、続いて $p=17$ が従う。

## 第6問　多項式の根の平方和

正の整数 $n$ に対し、複素数係数の $n$ 次多項式で $P(x^2-2)=P(x)P(-x)$ を満たすものを考える。根を重複度込みで $a_1,\ldots,a_n$ として、$S(P)=\sum_{k=1}^n a_k^2$ の全解にわたる総和を求める。

[多項式と不変多重集合の全単射](Jyoya/SixPoly.lean)を作り、[多重集合の数え上げ](Jyoya/SixCount.lean)を適用する。[主定理](Jyoya/Problem6.lean)は解を過不足なく集めた `Finset ℂ[X]` の存在と、次の2式を同時に示す。

$$
\#\{P\}=2^n,\qquad \sum_P S(P)=(4n+1)2^{n-1}.
$$

各多項式は1回ずつ数える。個々の多項式では `Polynomial.roots` が重複度を保ち、`S_eq_sum` が添字による和との一致を示す。

## ビルドと検証

Lean 4.33.1 を使用する。直接依存は [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) のみで、推移的依存も [lake-manifest.json](lake-manifest.json) に固定している。

```sh
cd 26Jyoyakesshyo
lake exe cache get $(awk '/^import Mathlib\./ {print $2}' Jyoya/*.lean | sort -u)
bash audit.sh local
```

個別に確認する場合は、たとえば `lake build +Jyoya.Problem3` を実行する。

- [Audit.lean](Audit.lean) で定理文を再掲し、6問の主定理を適用する。`#print axioms` の出力を検査する。
- [Reachability.lean](scripts/Reachability.lean) で6定理から宣言の型と証明本体を再帰的にたどる。許可する公理は `propext`、`Classical.choice`、`Quot.sound` のみ。
- [専用 CI](../.github/workflows/26jyoyakesshyo.yml) は依存のリビジョンも検査し、Linux 版 `con-leche` で6定理を `--verified` モードで再検証する。CI と同じバイナリを PATH に置いた環境では `bash audit.sh all` で再現できる。監査ログは `.lake/jyoya-audit/` に出力する。

問題の参照先は冒頭の投稿。定理文は提供された日本語の6問に基づく。Lean コード、解説、図は AI 支援により作成した。
