# ガウスの平方剰余相互法則の第二証明を Lean で読む

[英語の入口](README.md) · [検証手順](VERIFICATION.md) · [1801 年初版の第 260–262 条](https://www.e-rara.ch/download/pdf/1706930.pdf#page=50) · [1807 年仏訳](https://fr.wikisource.org/wiki/Recherches_arithm%C3%A9tiques/Section_cinqui%C3%A8me_%28suite_4%29)

このノートは先に実装した素数冪の降下法を扱う。一般の類群と両義類の計数から第 261 条を適用する証明は、[類群による第二証明](CLASSICAL-JA.md) を参照。

## どこから読むか

[Reciprocity.lean](GaussSecond/Reciprocity.lean) の `signed_reciprocity` が第 262 条の結論に近い。$p^*$ は $p\equiv1\pmod4$ なら $p$、$p\equiv3\pmod4$ なら $-p$ とする。相異なる奇素数 $p,q$ に対して

$$
\left(\frac{p^*}{q}\right)=\left(\frac{q}{p}\right).
$$

これを通常の積の式に直したのが `quadratic_reciprocity` である。法は Lean の `legendreSym` の第一引数なので、`legendreSym q p` は $\left(\frac{p}{q}\right)$ を意味する。

一番大切なのは、$p,q\equiv3\pmod4$ で決定数を $pq$ に変える理由だ。第 VIII・IX 項をそれぞれの方向へ適用しても、片方が非剰余ならもう片方は剰余という、互いに対偶の含意しか得られない。両方が剰余という可能性が残る。ガウスは二つの符号を一つの形式に載せる。

## 第 229 条から第 262 条 XI へ

ガウスの $(a,b,c)$ は $F(x,y)=ax^2+2bxy+cy^2$ を意味し、決定数は $D=b^2-ac$ である。[Character.lean](GaussSecond/Character.lean) の `eval_product` は

$$
F(x,y)F(z,w)=\big( axz+b(xw+yz)+cyw\big)^2-D(xw-yz)^2
$$

を証明する。ここには二つの用途がある。

1. $(x,y)$ が原始なら $xw-yz=1$ とでき、$m=F(x,y)$ に対して $m\mid B^2-D$ を得る。これが `represented_root` である。
2. $p\mid D$ なら右辺は法 $p$ で平方になる。二つの値が $p$ と素なら、ルジャンドル記号は等しい。これが `same_character` である。

[Genera.lean](GaussSecond/Genera.lean) の `Realized` は、決定数 $pq$ の形式が互いに素な座標で表す、$2pq$ と素な一つの整数値から二つの指標を取る。負の値も許す。`at_most_two` は実現した三組のうち必ず二組が等しいと述べる。

| 形式 | 法 $p$ の指標 | 法 $q$ の指標 | 証明 |
|---|---|---|---|
| $P=(1,0,-pq)$ | $+1$ | $+1$ | `principal` |
| $-P=(-1,0,pq)$ | $-1$ | $-1$ | `opposite` |
| $H=(q,0,-p)$ | $(q/p)$ | $(-p/q)$ | `mixed_form` |

$H(1,0)=q$ と $H(0,1)=-p$ はそれぞれ片方の法でしか使えない。そこで $H(2,1)=4q-p$ を取る。これは奇数で、法 $p$ で $4q$、法 $q$ で $-p$ に等しく、いずれも零でない。第 229 条を二度適用して各軸へ移る。最初の二組は異なるので第三の組はそのどちらかである。したがって

$$
\left(\frac qp\right)=\left(\frac{-p}q\right)=-\left(\frac pq\right).
$$

ここで最後の負号は第 I 項による。`both_three` はこの三形式による議論を実行する。

## 第 261 条を支える二つの証明

### 一般の計数

[Counting.lean](GaussSecond/Counting.lean) の `square_fiber`、`square_count`、`genus_bound` は有限可換群 $C$ と二乗すると自明になる指標系 $\chi$ に対して

$$
|C|=|C^2|\,|C[2]|,\qquad
C^2\subseteq\ker\chi,\qquad |\operatorname{im}\chi|\le |C[2]|
$$

を与える。平方の一つの原像で割れば、そのファイバーから核への全単射になる。これは第 260–261 条の抽象的な計数を独立に検証する部分である。

### この相互法則で必要な決定数

主証明では $D=p^*,pq$ の種の制約を、形式の冪、固有同値、両義類に対応する対角形式を使って直接証明する。この降下法では `genus_bound` は独立した補題にとどまる。一般の両義類数を求めて `genus_bound` を類群に適用するのは、別に実装した[類群による証明](CLASSICAL-JA.md)である。`genus_two` は実際には両指標が一致することまで示し、その帰結から `at_most_two` を証明する。上界だけを述べる原典との論理の差はここにある。

1. **有限性**　[Reduction.lean](GaussSecond/Reduction.lean) では、行列式 $1$ の変換で先頭係数の絶対値を最小にし、次に中間係数をずらす。非平方の $D$ では先頭係数は零にならない。座標の回転も許されるので $|b|< |a|\le |c|$ となる。さらに $|a|\le |D|$ が従い、先頭と中間の係数を決めれば残りも決まる。`reduction_pigeonhole` は無限列の中から固有同値な二項と実際の変換を返す。
2. **形式の冪と合成**　奇素数 $r\nmid D$ を取り、$D$ の法 $r$ での平方根を一つ選ぶ。[Lift.lean](GaussSecond/Lift.lean) はベズーの等式でこれを持ち上げ、$F_i=(r^i,b_i,c_i)$ を作る。$r\nmid b_i+b_j$ なので、平方の差から $r^i\mid b_i-b_{i+j}$ を得る。[Composition.lean](GaussSecond/Composition.lean) では二つのせん断で中間係数を $b_{i+j}$ に揃える。その後の式は次の通りである。

$$
(a,b,Ak)(x,y)\,(A,b,ak)(u,v)
=(aA,b,k)(xu-kyv,\;axv+Ayu+2byv).
$$

3. **主形式に戻る**　[Order.lean](GaussSecond/Order.lean) は $F_i\sim F_j$、$i<j$ を使う。変換行列を $\left(\begin{smallmatrix}R&S\\T&U\end{smallmatrix}\right)$ とすると $(b_i+b_j)T=r^j U-r^i R$ なので $T=r^iy$。`tower_compose` の $F_i F_0$ の場合に、先ほどの変換の第一列が出力されるように座標を選ぶ。$F_0$ は主形式に等価で、$r^i$ を消せば $x^2-Dy^2=r^{j-i}$ となる。もし $r\mid y$ なら $r\mid R,T$ となり、行列式 $1$ に反する。
4. **平方の障害を調べる**　[Descent.lean](GaussSecond/Descent.lean) で指数が $2k$ の場合、$A=(x+r^k)/2,B=(x-r^k)/2$ とする。$D\equiv1\pmod4$ より $x$ は奇数、$y$ は偶数。$AB=D(y/2)^2$、$A-B=r^k$、$r\nmid AB$ だから $A,B$ は互いに素である。$D$ の素因子を両側に配ると、$ab=D$ を満たす対角形式 $au^2-bv^2$ による $\pm r^k$ の表示が出る。
5. **対角形式の同定**　[Pell.lean](GaussSecond/Pell.lean) は正の非平方数に対するペル方程式の基本解の存在と最小性を Mathlib から使う。$(X+1)/2,(X-1)/2$ への同様の分解で、より小さい正の解に戻る分配を除外する。$D=p\equiv1\pmod4$ ではノルム $-1$ の単数を得る。$D=pq$ では $-1$ が法 $p$ で非剰余なので、$pu^2-qv^2=1$ または $qu^2-pv^2=1$ となる。[Pair.lean](GaussSecond/Pair.lean) はそこから行列式 $1$ の変換を作る。
6. **奇数指数へ**　符号の調整と原始性の保存を伴って指数を半減する。$D=p^*$ では [One.lean](GaussSecond/One.lean) の `genus_one`、$D=pq$ では [OddOrder.lean](GaussSecond/OddOrder.lean) と [Two.lean](GaussSecond/Two.lean) の `genus_two` に至る。後者では $u^2-pqv^2=\varepsilon r^m$、$m$ 奇数の同じ符号 $\varepsilon$ を二つの法で読む。素因子ごとに得た結論を `on_factors` で合成数に拡張する。

## 第 262 条の十一項

| 原典 | Lean の宣言 | 内容 |
|---|---|---|
| I | `neg_one_necessary` | 法が合成数でも $-1$ の平方根があれば $3\bmod4$ でない |
| II | `minus_one_of_one` | $p\equiv1\bmod4$ での $-1$ の符号 |
| III・VII | `two_of_one_seven` | 決定数 $\pm p\equiv1\bmod8$ の $(8,B,C)$ で奇数の $C>0$ を取る |
| IV・V | `two_necessary`、`neg_two_necessary` | 合成数にも有効な必要条件 |
| VI | `minus_two_of_three` | $D=2p$ の対角形式と法 $8$ による判別 |
| VIII・IX | `one_way` | 奇数 $M$、$p\nmid M$ に対する一方向の含意 |
| X・XI | `first_one`、`both_three` | 入れ替えと三形式により相互法則を完成 |

[Small.lean](GaussSecond/Small.lean)、[Eight.lean](GaussSecond/Eight.lean)、[EvenPell.lean](GaussSecond/EvenPell.lean)、[Supplements.lean](GaussSecond/Supplements.lean) を合わせると奇素数に対する $-1,2,-2$ の三つの必要十分条件になる。相互法則本体は $\pm2$ の補充法則を使わない。

原典は Gauss, *Disquisitiones arithmeticae*（1801）、第 5 章、とくに初版 pp. 411–417。史料の分冊は [ETH Zürich, Rar 5186](https://www.e-rara.ch/zut/content/structure/1254642) にある。以上は原典の論証を追って Lean 用に組み直したもので、条文の逐語訳ではない。
