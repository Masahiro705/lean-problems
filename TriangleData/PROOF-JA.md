# ユークリッド三角形の辺角データを特徴付ける

[最終定理 `TriangleData.full`](TriangleData.lean)　[定義](TriangleData/Basic.lean)　[検証記録](VERIFICATION.md)

## 独立に与えた六つの数

$a,b,c>0$ と $0<A,B,C<\pi$ を取る。辺と角は独立に指定できる。例えば辺を $1,1,1$ とし、三角とも直角に指定しても、ここまでの仮定は満たされる。

存在条件 $E$ は、複素数平面の同一直線上にない三点 $X,Y,Z$ が存在し、

$$
(|Y-Z|,|Z-X|,|X-Y|)=(a,b,c),\qquad
(\angle YXZ,\angle ZYX,\angle XZY)=(A,B,C)
$$

を満たすことである。`Matches` は Mathlib の距離、三点角、`Collinear` を直接使う。`nondegenerate_iff` が座標行列式による条件との一致を証明する。

$\Sigma$ を $A+B+C=\pi$ と書く。$S$ は正弦比例、$P$ は第一余弦定理の三式、$L$ は第二余弦定理の三式とする。第四の数値条件 $Q$ は

$$
a^2+b^2+c^2=2(bc\cos A+ca\cos B+ab\cos C).
$$

三つの弱い三角不等式 $a\le b+c,\ b\le c+a,\ c\le a+b$ を $\Delta$ と書く。証明した六条件の関係は

$$
E \iff (\Sigma\land S) \iff P \iff L \iff (\Sigma\land Q) \iff (S\land Q\land\Delta).
$$

元の六条件の定理には外接円半径による共通比の表示を含めていない。追加した [LP-003 の厳密座標と外接円の証明](EXACT-JA.md) では、外接円中心・半径二乗を直接計算する。一松信「[三角比の基本定理群は同値である](https://www.su-gaku.net/common/same/pdfjs/web/pdf/sankakudouchi.pdf)」『学習数学研究紀要』第3巻・第4巻（2022年）、49–52頁の三つの定理群から出発した。

## 数値条件から内角和が出る理由

[`Analytic.lean`](TriangleData/Analytic.lean) で正弦比例と二つの余弦定理の関係を証明した。$P$ の各式にその辺を掛けて加減すると $L$ を得る。逆に $L$ の最初の二式を加え、$2c$ で割ると $c=a\cos B+b\cos A$ である。他の二式も同様に得る。

この $c$ を使って平方完成すると

$$
a^2=(c-b\cos A)^2+b^2\sin^2 A
=a^2\cos^2 B+b^2\sin^2 A.
$$

正値性により $a\sin B=b\sin A$ となる。従って $(a,b,c)=k(\sin A,\sin B,\sin C)$ となる $k>0$ がある。これを射影の式に戻すと

$$
\sin C=\sin(A+B),\qquad \cos C=-\cos(A+B).
$$

$\sin C>0$ と $0<A+B<2\pi$ より $A+B<\pi$ が従う。余弦の単射性を $[0,\pi]$ 上で使えば $C=\pi-(A+B)$ が得られる。逆向きは正弦の加法定理である。

## 第四の等式の情報量

$L$ の三式を加えれば $Q$ になる。逆向きには $\Sigma$ が効く。`quad_factor` は、辺の正値性を使わず、$Q$ の左辺と右辺の差を

$$
(a-b\cos C-c\cos B)^2+(b\sin C-c\sin B)^2
$$

に分解する。これがゼロなら第一項がゼロになる。巡回置換すると $P$ の三式がすべてそろう。

内角和を外した場合の反例も厳密に検証した。

| 辺 | 角またはその余弦 | 成立する条件 | Lean 定理 |
|---|---|---|---|
| $(1,1,1)$ | $A=B=C=\pi/2$ | $S$ | `sine_without_sum` |
| $(1,1,1)$ | $(\cos A,\cos B,\cos C)=(0,3/4,3/4)$ | $Q$ | `quad_without_sum` |
| $(3,1,1)$ | $(\cos A,\cos B,\cos C)=(-1/6,17/18,17/18)$ | $S$ と $Q$ の両方 | `sine_and_quad_without_sum` |

最後の例では正弦がそれぞれ $\sqrt{35}/6,\sqrt{35}/18,\sqrt{35}/18$ で、$Q$ の両辺はともに $11$ になる。ところが $3>1+1$ である。前二例では三角不等式自体はすべて厳密に成立する。

## 正弦比例と二次式のもとで三角不等式から内角和を導く

$S,Q$ の両方を仮定すると、次の簡潔な判定ができる。

$$
\boxed{A+B+C=\pi\quad\Longleftrightarrow\quad
a\le b+c,\quad b\le c+a,\quad c\le a+b.}
$$

先に角の和が $\pi$ と分かれば、$S$ から $L$ が出て三辺の不等式はすべて厳密に成立する。逆向きの要点は、$Q$ が与える一本の等式から $L$ の三式を復元することにある。以下は [`WeakTriangle.lean`](TriangleData/WeakTriangle.lean) の証明である。

### 1. 余弦定理の両辺を別々に置く

$$
\begin{aligned}
x&=2bc\cos A,& X&=b^2+c^2-a^2,\\
y&=2ca\cos B,& Y&=c^2+a^2-b^2,\\
z&=2ab\cos C,& Z&=a^2+b^2-c^2.
\end{aligned}
$$

目標は $x=X,\ y=Y,\ z=Z$ である。$Q$ を書き直せば $x+y+z=X+Y+Z$ となる。一方、正弦比例 $S$ により

$$
K=(2bc\sin A)^2=(2ca\sin B)^2=(2ab\sin C)^2>0.
$$

三角形が存在するかどうかはまだ分からない。そこで面積を用いず、次の多項式を使う。

$$
\begin{aligned}
H&=XY+YZ+ZX\\
 &=(a+b+c)(-a+b+c)(a-b+c)(a+b-c)\ge 0.
\end{aligned}
$$

最後の不等式にだけ $\Delta$ が必要となる。$H+X^2=(X+Y)(X+Z)=4b^2c^2$ なので $\sin^2 A+\cos^2 A=1$ を使って

$$
x^2-X^2=y^2-Y^2=z^2-Z^2=H-K
$$

を得る。

### 2. 等号の可能性を残したまま消去する

$d_1=x-X,\ d_2=y-Y,\ d_3=z-Z$、$s_1=x+X,\ s_2=y+Y,\ s_3=z+Z$ とおくと、上の二つの関係は

$$
d_1+d_2+d_3=0,\qquad s_1d_1=s_2d_2=s_3d_3
$$

となる。最初の式を $s_2s_3$ 倍して後二項を置き換えると

$$
D d_1=0,\qquad D=s_1s_2+s_2s_3+s_3s_1
$$

を得る。各 $s_i$ で割る必要はない。巡回置換して $D d_2=D d_3=0$ も得られる。

ここで決め手となる恒等式は

$$
\boxed{D=H+3K+\tfrac12(d_1^2+d_2^2+d_3^2)>0.}
$$

実際、$D=\frac12((\sum s_i)^2-\sum s_i^2)$ に $\sum s_i=2(X+Y+Z)$ と $s_i^2+d_i^2=2(x_i^2+X_i^2)$ を代入し、各 $x_i^2-X_i^2=H-K$ を使えばよい。ただし $(x_i)=(x,y,z)$、$(X_i)=(X,Y,Z)$ である。

従って三つの差はすべてゼロとなり $L$ が成立する。ここまで内角和は使っていない。最後に $L$ から内角和と厳密な三角不等式を回収できる。たとえ $a=b+c$ を許して $H=0$ になっても $3K>0$ が残るため、この境界で解が生じることはない。

- `second_of_sine_quad_weak` が上の直接証明に対応する。
- `sum_iff_weak` は $S,Q$ のもとで $\Sigma\iff\Delta$ を与える。
- `strict_of_sine_quad_weak` は三つの不等号がすべて厳密になることを与える。

## 平面上での実現

[`Geometry.lean`](TriangleData/Geometry.lean) では、まず複素数の実部と虚部を展開して

$$
|Y-Z|^2=|Z-X|^2+|X-Y|^2-2\langle Y-X,Z-X\rangle_{\mathbb R}
$$

を証明する。三点角の定義を展開し、コーシー・シュワルツの不等式で逆余弦の引数の範囲を確かめて $E\Rightarrow L$ を得る。この過程で Mathlib の三角形に関する定理を呼び出す必要はない。

逆に $L$ が成立するとき

$$
X=0,\qquad Y=c,\qquad Z=b(\cos A+i\sin A)
$$

と取る。向き付き面積の2倍は $bc\sin A>0$ である。三距離を計算し、既に座標から導いた等式と $L$ を比較する。各角の余弦が指定値と等しくなるので $[0,\pi]$ 上の単射性で三角とも復元できる。

[`Nondegenerate.lean`](TriangleData/Nondegenerate.lean) では、逆に任意の非退化な実現から九つの範囲条件を回収する。従って `realizable_iff_valid_second` は六つの実数に追加仮定を置かない。同様に `strict_inequalities` では三角不等式を結論として得る。

## 合同類と写像の一意性

[`Congruence.lean`](TriangleData/Congruence.lean) で各三角形の底辺を $0,1$ に正規化する。残る点 $w$ の $|w|$ と $|w-1|$ から実部と虚部の絶対値が決まる。恒等写像または複素共役で二つの正規化された三角形を重ね、正規化を戻す。底辺長が等しいので尺度は相殺され、平面全体の全単射等長写像が得られる。

三つの非共線な基準点への距離が一致する二点について、距離の二乗を引き算すると、座標差に関する二本の一次方程式が得られる。係数行列の行列式は非零なので二点は一致する。従って、対応する三頂点を移す二つの等長写像は任意の点で一致する。

- `unique_isometry` は頂点の対応を固定したときの写像そのものの一意性を示す。
- `unique_class_iff` は合同関係による商集合での一意存在と実現可能性を同値にする。
- `quad_iff_unique_class` は任意の六実数について、範囲条件・内角和・第四の等式の連言を、合同類の一意存在と同値にする。
- `sine_quad_weak_iff_unique_class` は範囲条件・正弦比例・第四の等式・弱い三角不等式から、内角和を前提にせず合同類の一意存在を特徴付ける。

鏡映は許される。正三角形であっても、各頂点の送り先は固定されている。
