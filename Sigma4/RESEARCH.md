# 約数の四乗和の非単射性

[定理](Sigma4.lean) · [ATG の局所比較](S4Lean/Local.lean) · [三つ組の計算](S4Lean/Triple.lean) · [検証記録](VERIFICATION.md)

正整数上の $\sigma_4(n)=\sum_{d\mid n} d^4$ は単射でない。

証明の要点は、**先に記録した因子の指数で、ほかの因子の指数を予測する**ことにある。
三つの入力からなる行では、中央の二値のどちらが現れたかを知るだけで、子の符号の二乗予測誤差が $1$ から $8/9$ に下がる。
この情報を多数の行で共有する。ATG の局所比較を対角テンソルについて書き下すと、予測した分を取り除いた後の二次モーメントだけで単射性を検査できる。

## 1　必要な局所比較

有限集合 $A,B$ と、各 $q$ に対する有限集合 $J_q$ を取る。入力 $x\in A$ から先に $b(x)\in B$ を読み、次いで $X_q(x)\in J_q$ を得るとする。
各 $z\in B$ と $j\in J_q$ に実数 $g_q(z,j)$ を割り当てる。$\mathbb E$ は $A$ 上の一様平均を表す。次を仮定する。

$$
\mathbb E\,g_q(b(x),X_q(x))\ge0,\qquad
\left(\sum_{j\in J_q}e^{g_q(z,j)}\right)^2\le M_q \quad(\forall z).
$$

**局所比較の帰結**　$x\mapsto(b(x),X(x))$ が単射ならば

$$
|A|^2\le |B|^2\prod_q M_q. \tag{1}
$$

**証明**　対角成分の対数重みを $t_i$ とし、局所汎関数の指数を $\mathcal M(t)=\sum_i e^{t_i}$ と書く。
対角座標を単射に沿って制限すると $\mathcal M$ は増えない。直和では和を取り、テンソル積では積を取る。
ここで用いるテンソルは、各 $z$ ごとにテンソル積を作り、それらを直和したものである。対角座標 $(z,j)$ の対数重みは $\sum_q g_q(z,j_q)$ となる。
$e^t\ge1+t$ と単射に沿った制限によって

$$
\begin{aligned}
|A|&\le\sum_{x\in A}\exp\!\left(\sum_q g_q(b(x),X_q(x))\right)\\
&\le\sum_{z\in B}\prod_q\sum_{j\in J_q} e^{g_q(z,j)}
\le |B|\sqrt{\prod_q M_q}.
\end{aligned}
$$

これで (1) が従う。平均に関する仮定は入力全体で一度だけ確かめればよい。出力座標の独立性も、$b$ を固定した条件付きの平均評価も要らない。

**ATG との対応**　[Simultaneous adelic comparison and arithmetic tensor geometry](https://mathcommunity.github.io/oai-math-revised/papers/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf) の定義 1.1–1.2 と定理 1.3 の記法で、距離 1 の二点と素数 2 を取る。本証明の対数重みは有理数なので、共通分母を $N$ とすれば、対角成分を $2^{-Nt_i}$、尺度を $\lambda=1/(N\log 2)$ として $\exp P_\lambda=\mathcal M$ となる。成分は有理数でよく、制限写像は両端での整係数の座標射影である。
[Local.lean](S4Lean/Local.lean) はこの対角の場合を実数の対数座標で直接証明する。`restrict` と `blocks` が二つの操作を、`conditional` が (1) を与える。一般テンソル上の存在定理や大域的なアデール比較を仮定しない。

## 2　離散ガウス重みで予測誤差を測る

$J_q=\{0,\ldots,d_q\}$ とし、$Y_q=2X_q-d_q$ と置く。予測 $h_q:B\to\mathbb R$ と $Q_q\ge3$ が

$$
\mathbb E\,(Y_q-h_q(b))^2\le Q_q
$$

を満たすとする。$g_q(z,j)=\frac12-(2j-d_q-h_q(z))^2/(2Q_q)$ と取れば平均の条件が成立する。次の一様な上界から $M_q=4.27Q_q$ が使える。

$$
e\left(\sum_{j=0}^d\exp\!\left(-\frac{(2j-d-a)^2}{2Q}\right)\right)^2
 \le \frac{427}{100} Q\qquad(Q\ge3,\ a\in\mathbb R).
$$

実際、和を整数全体へ延長し $c=(d+a)/2$ とする。ポアソン和公式で

$$
\sum_{k\in\mathbb Z} e^{-2(k-c)^2/Q}
=\sqrt{\frac{\pi Q}{2}}\sum_{k\in\mathbb Z}e^{-\pi^2Qk^2/2}e^{2\pi i kc}
\le\sqrt{\frac{\pi Q}{2}}\left(1+\frac{2}{999999}\right).
$$

右辺の複素位相は絶対値 1 であり、$\pi^2 Q/2>14$ と $e^{14}>10^6$ で裾を幾何級数に抑えた。
最後に $\pi<3.141593$ と $e<2.718282$ を使う。
[Shift.lean](S4Lean/Shift.lean) が平行移動を、[Theta.lean](S4Lean/Theta.lean) が原点の評価を証明する。
**中心をずらしても上界が変わらない**ことが、複数の行を一緒に扱える理由である。

## 3　数論から有限集合へ

相異なる素数 $p_i$ に対し $p_i^4+1$ を因子の積に表示する。各因子に一行を割り当て、同じ入力が何度現れてもよいものとする。行の長さを $d_q$、各位置が指す入力を $i(q,k)$ と書く。
ビット列 $x$ が選ぶ整数 $n(x)=\prod_{i:x_i=1}p_i$ は互いに異なる。乗法性により

$$
\sigma_4(n(x))=\prod_q a_q^{X_q(x)},\qquad
X_q(x)=\sum_{k=1}^{d_q}x_{i(q,k)}.
$$

因子 $a_q$ は素数でなくてもよい。したがって指数ベクトルの衝突で十分である。
[Products.lean](S4Lean/Products.lean) は、入力別と因子別の出現位置の対応が全単射であることから積を並べ替える。

幾つかの行を選び、これらと入力の二部グラフが森を成すようにする。木の根を入力に取り、各選択行を親一つと子 $t_j=d_j-1$ 個に向き付ける。
選択行の和を $\lfloor d_j/2\rfloor$ または $\lceil d_j/2\rceil$ に制限する。許される入力集合を $A$、選択行の和の候補全体を $B$ とする。根の数を $r$ として

$$
|A|=2^r\prod_j\frac{c_j}{2}\binom{d_j}{\lfloor d_j/2\rfloor},
\qquad |B|=\prod_j c_j,\qquad c_j=1+(d_j\bmod 2).
$$

各根のビットと、各行で親と異なる子の集合を記録すれば全入力を復元できる。親を固定したときの中央配置の数は、全反転により両方の親値で等しい。
[Geometry.lean](S4Lean/Geometry.lean) はこの符号化と数え上げを与える。

## 4　三つ組の予測と木の反転

$s_i=2x_i-1$ とする。長さ 3 の選択行 $j$ では $S_j=2X_j-3$ は多数派の符号で、$b$ から分かる。
その行の子 $i$ に $P_i=S_j$、それ以外の入力に $P_i=0$ を割り当て、$z_i=3s_i-P_i$ とする。各入力が子として現れる選択行は高々一つである。

親を固定すると、二人の子のうち親と異なるのは、第一子だけ、第二子だけ、または両方である。この三通りは等確率である。指定した子が多数派に属するのは二通りなので

$$
w_i:=\mathbb E\,z_i^2=
\begin{cases}
(4+4+16)/3=8 & \text{三つ組の子},\\
9 & \text{それ以外}.
\end{cases}
$$

この三通りを [Triple.lean](S4Lean/Triple.lean) がカーネルで確認する。さらに $\mathbb E(s_iS_j)=1/3$ なので、係数 $1/3$ は $S_j$ の定数倍による二乗予測で最良である。

残る行 $q$ について $h_q(b)=\frac13\sum_k P_{i(q,k)}$ を用いる。
ある木を丸ごと反転すると、その木に属する $z_i$ だけが符号を変える。異なる木の交差項の平均は 0 になる。同じ木の中では $2uv\le u^2+v^2$ を使う。
行 $q$ で位置 $k$ と同じ木にある位置の個数を $\ell_{qk}$ とすれば

$$
9\mathbb E\,(Y_q-h_q(b))^2
=\mathbb E\left(\sum_k z_{i(q,k)}\right)^2
\le \sum_k \ell_{qk}w_{i(q,k)}.
$$

[Repeated.lean](S4Lean/Repeated.lean) は木の色ごとに並べた位置の区間長で $\ell_{qk}$ を上から抑え、[Prediction.lean](S4Lean/Prediction.lean) が誤差評価を組み立てる。

## 5　最後の整数比較

$D_q=\max(27,\sum_k \ell_{qk}w_{i(q,k)})$ と置き、$Q_q=D_q/9$ を使う。
残余行数を $m$ とすると、(1) によれば単射ならば

$$
R=\frac{|A|^2\,900^m}{|B|^2\,427^m\prod_q D_q}\le1.
$$

実際の表には 551,500 個の素数、170,483 個の根、211,070 本の選択行、101,062 本の残余行がある。うち 14,873 本の三つ組の子を 282,549 箇所で使う。
[独立の整数検査](recheck.py) は同一の表に対する次の二つの区間を整数のシフトと比較だけで確かめる。

| 予測 | 判定比 |
|---|---|
| すべて 0 とし全費用を 9 にする | $2^{-414}<R_0<2^{-413}$ |
| 三つ組の多数派を使う | $2^{420}<R<2^{421}$ |

従って単射性と矛盾する。前者の失敗は、この特定の上界に関する比較である。
[Lean の検査](S4Lean/Core.lean) は証明に必要な後者の $R>1$ を直接確認する。
[Packed.lean](S4Lean/Packed.lean) は任意の配列で検査が通れば非単射であることを証明し、[最終定理](Sigma4.lean) は実際の配列へ適用する。

**系**　最大重複度を $\mu$ とすれば、各ファイバーの要素に $1,\ldots,\mu$ の番号を付け、$B$ にこの番号を追加できる。よって $R\le\mu^2$ となり、この表には $2^{210}$ を超える重複がある。この強い数値的な系は解説上の帰結であり、Lean の公開定理は非単射性である。
