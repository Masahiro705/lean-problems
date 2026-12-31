# ガウスの第二証明を類群から読む

[初版第 260–262 条](https://www.e-rara.ch/download/pdf/1706930.pdf#page=50) · [第 257–263 条の仏訳](https://fr.wikisource.org/wiki/Recherches_arithm%C3%A9tiques/Section_cinqui%C3%A8me_%28suite_4%29) · [主定理](GaussSecond/Classical/Law.lean) · [検証記録](VERIFICATION.md) · [別実装の降下法](RESEARCH.md)

第 262 条 XI の三形式のうち、最初の二つだけで、実現しうる指標の組をすべて使い切る。なぜ二組で足りるのか。ここでは第 258 条の両義類数と第 260 条の平方写像の計数から、**第 261 条の「候補の高々半分」**を一般の決定数で証明し、そこに $D=pq$ を代入する。

```lean
import GaussSecond.Classical

open GaussSecond.ClassicalProof

#check cls_mul
#check ambiguous_count
#check complete_limit
#check quadratic_reciprocity
```

[AuditClassical.lean](AuditClassical.lean) は、これらの主張を展開した型でも検査する。相互法則の仮定は $p,q$ が相異なる奇素数であることだけである。Lean では `legendreSym p q` の法が $p$ である。

## 1. どの類を数えるか

ガウスの記法を使う。$(a,b,c)$ は $F(x,y)=ax^2+2bxy+cy^2$、決定数は $D=b^2-ac$ であり、現代の判別式は $4D$ となる。対象は $\gcd(a,2b,c)=1$ の固有原始形式で、$D<0$ のときは正定値に限る。整数 $D$ は平方数でないとする。**平方因子は許す。** この区別は第 261 条に必要で、例えば $D=9$ なら主形式とその負が法 $3$ で両方の符号を実現する。

[Classes.lean](GaussSecond/Classical/Classes.lean) の `Classes D` は行列式 $+1$ の整数変換で割った商 $C_D$ である。`cls_eq` は商での等号から実際の変換を取り出せることも述べる。有限性は [Reduction.lean](GaussSecond/Reduction.lean) による。異なる類を無限に選べば、簡約後の係数が一致する二項があり、固有同値になる。

[Forms.lean](GaussSecond/Classical/Forms.lean) の `concordant` は、二つの類から先頭係数が互いに素で、中間係数が一致する代表を取る。[Group.lean](GaussSecond/Classical/Group.lean) の `cls_mul` は次の合成規則を証明する。

$$
[(a,b,Ak)]\,[(A,b,ak)]=[(aA,b,k)],\qquad \gcd(a,A)=1.
$$

どの代表を使っても同じ積となることを、[向きを記録した格子](GaussSecond/Classical/Lattice.lean) で確認する。形式に $(a,I_F)$ を対応させる。ここで $I_F=(a,b+\sqrt D)$ は $\mathbb Z[\sqrt D]$ のイデアルである。二組 $(a,I_F),(A,I_G)$ の同値条件は、ノルムが零でない $\alpha,\beta$ が存在して

$$
\alpha I_F=\beta I_G,\qquad N(\alpha)a=N(\beta)A
$$

となることである。第二式が基底の向きを管理する。この条件と形式の固有同値を両方向に証明してから、[積と共役](GaussSecond/Classical/Products.lean) を計算する。これで $C_D$ に有限可換群の構造が入り、単位元は $[(1,0,-D)]$、逆元は $[(a,-b,c)]$ となる。

## 2. 第 257–258 条で両義類を二通りに数える

両義類は $C=C^{-1}$、すなわち $C^2=1$ の類である。主類も一つに数える。`two_torsion_iff` によって、これは代表 $F$ が行列式 $-1$ の自己同型 $R$ を持つことと同値である。ここで $R$ も一緒に指定した組を数えると、同じ類が何度現れるかをあとで正確に割り戻せる。

### 正規形の側から

[Reflection.lean](GaussSecond/Classical/Reflection.lean) は、反射の固定直線上の原始ベクトルを第一列に取って基底を作る。第二列に第一列の整数倍を加えると、反射を次の形にできる。

$$
R_m=\begin{pmatrix}1&m\\0&-1\end{pmatrix},
\qquad m=0,1,\qquad 2b=ma.
$$

`normal_unique` が反射を保つ固有同値の下での一意性を与える。[Labels.lean](GaussSecond/Classical/Labels.lean) は二型を互いに素な二因子の組と対応させる。

| 条件 | 分解 | 存在条件 |
|---|---|---|
| $b=0$ | $D=a(-c)$ | 常に存在 |
| $a=2b$、$b$ が奇数 | $D=b(b-2c)$ | $D\equiv3\pmod4$ |
| $a=2b$、$b$ が偶数 | $D/4=(b/2)(b/2-c)$ | $8\mid D$ |

互いに素な二因子への分解では各素数冪を丸ごと左右の一方に配る。[unitary_card](GaussSecond/Classical/Unitary.lean) がその個数を与える。$8\mid D$ なら $D/4$ にも因子 $2$ が残るため、異なる素因数の数は変わらない。先頭係数の符号は $D>0$ で二通り、$D<0$ で一通りである。従って、$\omega$ を異なる素因数の個数として

$$
n(D)=2^{\omega(|D|)}
\begin{cases}
2 & D\equiv3\pmod4\ \text{or}\ 8\mid D,\\
1 & \text{otherwise}
\end{cases}
$$

と書けば、正規形の総数は $D>0$ で $2n(D)$、$D<0$ で $n(D)$ になる。

### 一つの両義類の側から

[Auto.lean](GaussSecond/Classical/Auto.lean) の `Form.auto_surj` は、固有自己同型をすべて

$$
U(x,y)=\begin{pmatrix}x-by&-cy\\ay&x+by\end{pmatrix},
\qquad x^2-Dy^2=1
$$

と書けることを示す。反射 $R$ を一つ固定すると、ほかの反射は $UR$ の形になる。$RVR^{-1}=V^{-1}$ なので、$V$ による共役で $UR$ は $V^2UR$ になる。したがって反射を指定する仕方は、ノルム $1$ の単数をその平方で割って数えられる。

$D>0$ では単数は $\pm\varepsilon^j$ と書け、符号と $j$ の偶奇で四通りになる。ここで Mathlib のペル方程式の基本解の理論を使う。$D<-1$ では $\pm1$ の二通り。$D=-1$ では単数が四つに増えるが平方も二つになるため、商の位数は二のままである。[Fiber.lean](GaussSecond/Classical/Fiber.lean) の `normal_fiber` と [Ambiguous.lean](GaussSecond/Classical/Ambiguous.lean) の `marks_per_class` は、各類の上にある正規形と、これらの有限集合との全単射の存在を示す。

二通りの総数を等置すれば、正負いずれでも第 258 条の式になる。

$$
\boxed{2\,|C_D[2]|=n(D)}
$$

これが `ambiguous_count` の主張である。式を二倍した形にしたので、$\omega(1)=0$ のときにも自然数の指数の切り捨てが起きない。検算では次の値を一般定理から導いている。

| $D$ | $-1$ | $-5$ | $-12$ | $-16$ | $-161$ | $8$ | $77$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| 両義類数 | 1 | 2 | 2 | 2 | 4 | 2 | 2 |

## 3. 第 260–261 条で実現する種の数を抑える

奇素数 $\ell\mid D$ の指標は、形式が表す $\ell$ と素な値のルジャンドル記号である。[Genus.lean](GaussSecond/Classical/Genus.lean) では、第 229 条の恒等式から値の選択によらないことを、合成規則から乗法性を証明する。

[Dyadic.lean](GaussSecond/Classical/Dyadic.lean) では、奇数の表示値を使い、法 $8$ で $1,t$ なら $+1$、それ以外なら $-1$ となる指標を定める。[Complete.lean](GaussSecond/Classical/Complete.lean) は次の成分を全奇素因子の成分に加える。

| $D\bmod8$ | 採用する $t$ |
|---|---|
| $1,5$ | なし |
| $3,4,7$ | $5$ |
| $2$ | $7$ |
| $6$ | $3$ |
| $0$ | $5,7$ |

$8\mid D$ では $t=3$ の指標は残る二つの積になる。[complete_eq_iff](GaussSecond/Classical/CharacterEquality.lean) が、ベクトルの一致と、冗長なものを含めた全指標の一致との同値を保証する。`character_vector_card` は、実現可能性をまだ問わない符号の組の総数が、上で計算した $n(D)$ に等しいことを示す。

完全指標を $\chi_D$ と書く。平方の類はすべてその核に入り、平方写像の各非空ファイバーの大きさは $|C_D[2]|$ である。[Counting.lean](GaussSecond/Counting.lean) の `genus_bound` をここで構成した群に適用する。

$$
|\operatorname{im}\chi_D|
=\frac{|C_D|}{|\ker\chi_D|}
\leq \frac{|C_D|}{|C_D^2|}
=|C_D[2]|=\frac{n(D)}{2}.
$$

この最後の上界が [complete_limit](GaussSecond/Classical/Complete.lean) である。必要な包含は $C_D^2\subseteq\ker\chi_D$ だけである。逆包含にあたる第 286 条の主種定理や、実現数が常にちょうど半分になるという結論は仮定していない。

## 4. 第 262 条の二つの適用

[projection_limit](GaussSecond/Classical/Projection.lean) は完全指標の像から指定された成分の像への全射を作る。以下の二箇所はともにこの補題を使う。

**VIII–X、XI の一部。** $p^*=(-1)^{(p-1)/2}p$ なら $D=p^*\equiv1\pmod4$ で $n(D)=2$。実現する符号は主類の $+1$ だけである。奇数 $M$ が $p$ と素で $B^2\equiv p^*\pmod M$ なら、[Prime.lean](GaussSecond/Classical/Prime.lean) は $(M,B,(B^2-p^*)/M)$ を作り、$\left(\frac{M}{p}\right)=1$ を得る。これは合成数に対しても成り立つ一方向の含意である。相異なる奇素数の少なくとも一方が $1\bmod4$ の場合は、二つの向きに適用し、$-1$ の補充法則で符号をそろえる。

**XI の残り。** $p,q\equiv3\pmod4$ なら $D=pq$ と置き直す。$n(D)=4$ なので実現する指標の組は高々二つである。

| 形式 | 法 $p$ | 法 $q$ |
|---|---|---|
| $(1,0,-pq)$ | $+1$ | $+1$ |
| $(-1,0,pq)$ | $-1$ | $-1$ |
| $(q,0,-p)$ | $\left(\frac{q}{p}\right)$ | $\left(\frac{-p}{q}\right)$ |

[ThreeForms.lean](GaussSecond/Classical/ThreeForms.lean) の `three_forms` は第三行の二成分を別々の座標軸で読む。最初の二行が異なるため、第三行はどちらかと一致する。従って $\left(\frac{q}{p}\right)=\left(\frac{-p}{q}\right)=-\left(\frac{p}{q}\right)$ を得る。[Law.lean](GaussSecond/Classical/Law.lean) は両場合を `signed_reciprocity` に統合し、通常の積の式に直す。

**補充法則 I–VII。** [Dyadic.lean](GaussSecond/Classical/Dyadic.lean) は $D=-1,2,-2$ の必要条件を、[Prime.lean](GaussSecond/Classical/Prime.lean) と [Eight.lean](GaussSecond/Classical/Eight.lean) は反対向きに必要な形式を扱う。VI では [Six.lean](GaussSecond/Classical/Six.lean) で $D=2p$ を使う別証を採用した。$p\equiv3\pmod8$ のとき $(p,0,-2)$ の法 $8$ の符号を法 $p$ の符号に移す。[Supplements.lean](GaussSecond/Classical/Supplements.lean) が三つの必要十分条件をまとめる。相互法則本体は $\pm2$ の補充法則に依存しない。

## 5. 原典との差と検証方法

ガウスの類の合成、両義類数、平方に写る類の個数、種の上界、各決定数への適用という論理順序を保った。合成の選択独立性には向き付き格子を使い、不定値の場合の周期に沿った計数は反射の共役とペル方程式による計数に置き換えた。対象は第 261 条の固有原始形式である。

`bash audit.sh --classical --replay` をこのディレクトリで実行する。[検証の手順](README.md#build) と [監査規則](scripts/audit.py) を参照。CI の `GaussSecond-classical-audit` に入る `proof-paths.txt` には、積の式から上の二つの分岐を通り、正規形の個数、各類の重複度、平方写像の計数に至る六経路が記録される。型に名前が出ただけでは、この検査を通らない。
