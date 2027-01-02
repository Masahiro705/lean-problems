# 4 回だけ勝つサイコロの勝率差

## 1　どのくらいの速さで公平に近づくか

A の目は $(1,1,4,4,5,6)$、B の目は $(0,1,2,6,6,6)$。どの面も等確率で出るとし、全ての試行は互いに独立とする。$X=B-A$ の独立なコピーを足して $S_n=X_1+\dots+X_n$ と置く。本稿では勝率差を次のように定める。

$$
\Delta_n=P(S_n>0)-P(S_n<0)=E[\operatorname{sgn}S_n].
$$

同点の寄与は 0 で、引き分けを除いて条件付ける操作はしない。既存の [Fourier 証明](https://github.com/Masahiro705/lean-problems/blob/main/AntiInductiveDice/PROOF-JA.md) によれば、正の整数 $n$ のうち $\Delta_n<0$ となるのは $n=4$ だけである。ここでは大きな $n$ での差の大きさを決定する。

> **定理 1　サイコロの二項漸近展開**
>
> $$
> \Delta_n=\frac{C_0}{\sqrt n}
> \left(1+\frac{1666737}{1815848\,n}+O(n^{-2})\right),
> \qquad C_0=\frac{1}{6\sqrt{2\pi}\,(61/6)^{3/2}}.
> $$
>
> 従って $\sqrt n\,\Delta_n\to C_0=0.0020511193820139519\ldots$ であり、
> $n(\sqrt n\,\Delta_n-C_0)\to C_1=0.001882688730235013\ldots$ となる。

### 36 通りから直接求めたモーメント

同じ目の面も区別すると、$X$ の各値の重複度は次のとおりである。

| $X$ | $-6$ | $-5$ | $-4$ | $-3$ | $-2$ | $-1$ | $0$ | $1$ | $2$ | $3$ | $4$ | $5$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 個数 | 1 | 2 | 4 | 3 | 2 | 2 | 5 | 5 | 6 | 0 | 0 | 6 |

$m_j=E[X^j]$ と書く。各列の重複度に $X^j$ を掛けて足すと、$j=1,\ldots,5$ の順に $36m_j$ は $0,366,-18,7698,30$ となる。よって

$$
(m_1,m_2,m_3,m_4,m_5)=(0,61/6,-1/2,1283/6,5/6).
$$

中心極限定理の対称な正規分布だけを見れば左右の差は消える。最初に残るのは第三モーメントによる位相のずれである。次の項では、位相の五次項、振幅の四次項、正弦の非線形性、そして同点を 0 と数える格子固有の補正が同時に現れる。

**Lean 形式化**　主極限、二項展開の剰余評価、一般格子の漸近定理と収束の必要十分条件を証明した。第 8 節では、計算機検証した一様評価を紙上の証明と比較する。

## 2　既存の上界と下界から主極限を証明する

$\phi(t)=E[e^{itX}]$ とする。既存の連続関数 $H_n$ について、次の二つの恒等式を使う。右の式は開区間だけで使うため、端点の除算は発生しない。

$$
\pi\Delta_n=\int_0^\pi H_n(t)\,dt,\qquad
H_n(t)=w(t)\operatorname{Im}(\phi(t)^n),\quad
w(t)=\cot(t/2)\quad(0<t<\pi).
$$

### 虚部の挟み撃ち

$r=|\phi(t)|$, $y=\operatorname{Im}\phi(t)$ とする。任意の複素数 $z$ で
$|\operatorname{Im}z^n|\le n|z|^{n-1}|\operatorname{Im}z|$ が成り立つ。これは $z^{n+1}=z^nz$ の虚部をとり、帰納法を使えばよい。既存の下界と合わせると、$0<t\le1/2$, $n\ge3$ で、$p=nw(t)y$ として

$$
p r^{n-1}-\tfrac43p(ny)^2 \le H_n(t)\le p r^{n-1}.
$$

実際、既存の下界の誤差項にはさらに $r^{n-3}\le1$ が掛かる。ここで $w,y$ は非負である。固定した $x>0$ について $t=x/\sqrt n$ と置く。$u=1-\cos t$ とすると、既存の多項式表示は

$$
y=\sin t\, B(u),\quad B(u)=u/6+O(u^2),\qquad
r^2=N(u)=1-(61/3)u+O(u^2).
$$

$nu\to x^2/2$ より、$p=(1+\cos t)nB(u)\to x^2/6$、$ny\to0$。また $n(r-1)=n(N(u)-1)/(r+1)\to-61x^2/12$ だから $r^{n-1}\to e^{-61x^2/12}$。以上より

$$
H_n(x/\sqrt n)\longrightarrow (x^2/6)e^{-61x^2/12}.
$$

### 積分の外に極限を出せる理由

$0<x<\pi\sqrt n$ の外で被積分関数を 0 とする。$t\le1/2$ では $w\le4/t$, $0\le y\le t^3/9$, $r\le e^{-12t^2/5}$ なので、$n\ge2$ で絶対値は $\frac49x^2e^{-x^2}$ 以下。$t>1/2$ では $w\le8$ かつ $r\le1/2\le e^{-t^2/32}$ だから $8e^{-x^2/32}$ 以下となる。二つの上界の和は可積分である。従って優収束定理とガウス積分から、$v=61/6$ として

$$
\lim_{n\to\infty}\sqrt n\,\Delta_n
=\frac{1}{6\pi}\int_0^\infty x^2e^{-vx^2/2}\,dx
=\frac{1}{6\sqrt{2\pi}\,v^{3/2}}.
$$

## 3　次の項を作る四つの寄与

$\log\phi(0)=0$ となる原点近くの対数を使う。$v=m_2$ とし、以下の $a,b,d$ を定める。平均 0 なので $\log(1+z)=z-z^2/2+\cdots$ に $z=\phi(t)-1$ を入れると

$$
\begin{aligned}
\operatorname{Re}\log\phi(t)&=-vt^2/2+d t^4+O(t^6),&
 d&=(m_4-3v^2)/24=-385/96,\\
\operatorname{Im}\log\phi(t)&=a t^3+b t^5+O(t^7),&
 a&=-m_3/6=1/12,\\
&& b&=(m_5-10v m_3)/120=31/72.
\end{aligned}
$$

とくに $m_5/120$ をそのまま使うと、対数の二次項から出る $-v m_3/12$ を落とす。次に $t=x/\sqrt n$ とし、振幅、位相の正弦、重みを別々に展開する。以下の $O_x$ は、まず $x$ を固定した表示である。積分後の誤差は第 5 節で評価する。

$$
\begin{aligned}
r^n &= e^{-vx^2/2}\bigl(1+d x^4/n+O_x(n^{-2})\bigr),\\
\sin(n\arg\phi)&=\frac{a x^3}{\sqrt n}
 +\frac{b x^5-a^3x^9/6}{n^{3/2}}+O_x(n^{-5/2}),\\
w(t)&=\frac{2\sqrt n}{x}-\frac{x}{6\sqrt n}+O_x(n^{-3/2}).
\end{aligned}
$$

積をとると $H_n(x/\sqrt n)=e^{-vx^2/2}(2ax^2+Q(x)/n+O_x(n^{-2}))$ である。

$$
Q(x)=\underbrace{2b x^4}_{\text{phase}}
-\underbrace{a x^4/6}_{\text{lattice}}
+\underbrace{2ad x^6}_{\text{amplitude}}
-\underbrace{a^3x^8/3}_{\text{sine}}.
$$

$J_j=\int_0^\infty x^j e^{-vx^2/2}dx$ とする。部分積分で $J_{j+2}=(j+1)J_j/v$。従って $J_4/J_2=3/v$, $J_6/J_2=15/v^2$, $J_8/J_2=105/v^3$ であり、

$$
\frac{C_1}{C_0}
=\frac3v\left(\frac ba-\frac1{12}\right)
 +\frac{15d}{v^2}-\frac{105a^2}{6v^3}
=\frac{1666737}{1815848}.
$$

この比は $a\ne0$ の場合に限って使える。第三モーメントが 0 の場合にも $Q$ 自体と積分公式は有効である。格子補正を落とすと、比は $1/(4v)=3/122$ だけ過大になる。

## 4　一般の格子分布では何が変わるか

ここから $X$ は非退化、平均 0 の格子確率変数とし、各回は独立同分布とする。台を $\lambda+h\mathbb Z$ に含める **最大の格子幅** $h>0$ をとる。$Y=X/h$, $\alpha=\lambda/h$, $u=\{n\alpha\}\in[0,1)$ と置く。以下の $m_j,v,a,b,d$ は全て $Y$ に対し第 3 節と同じ式で定める。$\psi(t)=E[e^{itY}]$ と書く。

### 符号の変化を一つの原子で表す

$S_n/h=K+u$ で $K$ は整数値である。$0<u<1$ のとき、$\operatorname{sgn}(K+u)$ と $\operatorname{sgn}K$ が違うのは $K=0$ だけである。この場合の差は 1 なので、$\epsilon=\mathbf1_{\{u>0\}}$ とすると

$$
\Delta_n=E[\operatorname{sgn}K]+\epsilon P(K=0).
$$

整数 $k$ について $\pi^{-1}\int_0^\pi w(t)\sin(kt)\,dt=\operatorname{sgn}k$ は既存の恒等式。さらに $\pi^{-1}\int_0^\pi\cos(kt)\,dt=\mathbf1_{\{k=0\}}$。$E|K|<\infty$ かつ $|w(t)\sin(Kt)|\le 2|K|$ なので無限台でも期待値と積分を交換できる。$E e^{itK}=e^{-iut}\psi(t)^n$ を代入すると

$$
\begin{aligned}
\pi\Delta_n&=\int_0^\pi [A_u(t)\operatorname{Re}(\psi(t)^n)+
                              D_u(t)\operatorname{Im}(\psi(t)^n)]\,dt,\\
A_u(t)&=\epsilon\cos(ut)-w(t)\sin(ut),\\
D_u(t)&=\epsilon\sin(ut)+w(t)\cos(ut).
\end{aligned}
$$

ここで実部と虚部はそれぞれ冪をとった後のものである。$t\downarrow0$ で、$u$ に一様に

$$
\begin{aligned}
A_u(t)&=g+q t^2+O(t^4),& g&=\epsilon-2u,& q&=u(1-u)(1-2u)/6,\\
D_u(t)&=2/t+f t+O(t^3),&&& f&=u(1-u)-1/6.
\end{aligned}
$$

$u=0$ では $g=0$ とする点が大切である。$u\downarrow0$ での右極限は 1 であり、同点にどう対処するかがこの不連続に現れる。

### 主項

$E|X|^3<\infty$ ならば、第 5 節で示す優収束により

$$
\boxed{\sqrt n\,\Delta_n=
\frac{h g}{\sigma\sqrt{2\pi}}-\frac{E[X^3]}{3\sigma^3\sqrt{2\pi}}+o(1)},
\qquad \sigma^2=E[X^2].
$$

## 5　積分後の誤差を一様に評価する

**定理 2**　前節の設定で $E|X|^5<\infty$ とする。$g,q,f$ は各 $n$ で決まる。すると

$$
\begin{aligned}
\sqrt n\,\Delta_n&=\frac{1}{\sqrt{2\pi v}}
 \left[g+\frac{2a}{v}+\frac{L(u)}n\right]+o(n^{-1}),\\
L(u)&=\frac qv+\frac{3(gd+2b+af)}{v^2}
 +\frac{15(2ad-ga^2/2)}{v^3}-\frac{35a^3}{v^4}.
\end{aligned}
$$

$E|X|^7<\infty$ なら右辺の剰余は $O(n^{-2})$。第 1 節のサイコロでは $h=1,u=0$ であり、第 3 節の計算と合わせて定理 1 を得る。

### 証明　原点以外を除く

$|\psi(t)|=1$ なら単位円上の $e^{itY}$ はほとんど確実に一定である。従って台の差全てに $t$ を掛けると $2\pi\mathbb Z$ に入る。最大幅で割ったので台の差の最大公約数は 1。従って $0<t\le\pi$ では $|\psi(t)|<1$。小さな $\delta>0$ を固定すれば $[\delta,\pi]$ の寄与はスケール後も $O(\sqrt n\,\rho^n)$、ある $\rho<1$ で抑えられる。

$0<t\le\delta$ では $|\psi(t)|\le e^{-ct^2}$、$|\operatorname{Im}\psi(t)|\le Ct^3$ である。前節の $A_u$ は有界で $D_u=O(1/t)$。第 2 節の冪の上界を使えば、$x=\sqrt n\,t$ に変換した被積分関数は $n\ge2$ で $C'(1+x^2)e^{-cx^2/2}$ 以下の絶対値を持つ。ここまでは第三絶対モーメントで足りる。各固定 $x>0$ で $n\arg\psi(x/\sqrt n)=ax^3/\sqrt n+o(n^{-1/2})$ かつ $|\psi|^n\to e^{-vx^2/2}$。従って $e^{-vx^2/2}(g+2ax^2)$ との差が 0 に収束し、優収束で前節の主項を得る。$g$ 自体の収束は不要である。

### 証明　展開できる範囲を切り出す

$x>n^{1/12}$ の積分は上の評価から任意の負冪より小さい。展開後のガウス関数と多項式の積も同様。残る $0<x\le n^{1/12}$ で $U=n\operatorname{Re}\log\psi(t)+vx^2/2$、$V=n\operatorname{Im}\log\psi(t)$ と置く。七次までの絶対モーメントがあれば、特性関数を積分内で七階まで微分でき、共役対称性と Taylor の定理により

$$
U=d x^4/n+O(x^6/n^2),\qquad
V=a x^3/\sqrt n+b x^5/n^{3/2}+O(x^7/n^{5/2}).
$$

## 6　剰余の積分と極限の存在条件

この範囲で $U,V$ は一様に 0 に近づく。従って指数、余弦、正弦の Taylor 剰余から、ある非負係数の固定多項式 $P$ を使って

$$
\begin{aligned}
e^U&=1+d x^4/n+O(P(x)/n^2),\\
\cos V&=1-a^2x^6/(2n)+O(P(x)/n^2),\\
\sin V&=a x^3/\sqrt n+(b x^5-a^3x^9/6)/n^{3/2}
                  +O(xP(x)/n^{5/2}).
\end{aligned}
$$

最後の誤差は $O((x^7+x^{11}+x^{15})/n^{5/2})$ でよい。これが $D_u$ の $1/x$ を相殺する。$e^U(A_u\cos V+D_u\sin V)$ に代入すると、定数項は $g+2ax^2$、$1/n$ の係数は

$$
q x^2+(gd+2b+af)x^4+(2ad-ga^2/2)x^6-(a^3/3)x^8.
$$

残差には $e^{-vx^2/2}$ を戻すと可積分な $e^{-vx^2/2}P_1(x)/n^2$ が上界になる。$P_1$ は定数に依存してよいが $u,n$ に依存しない。$J_0/\pi=1/\sqrt{2\pi v}$ と第 3 節の漸化式を用いれば定理 2 の式になる。

五次までなら $\log\psi$ は $C^5$ である。$U$ と $V$ の余りはそれぞれ $o(x^4/n)$ と $o(x^5/n^{3/2})$ に置き換えられる。$t\le n^{-5/12}$ なので、両者の小さい係数は一様に $\eta_n\to0$ で抑えられる。指数と正弦・余弦の平均値評価を使うと、積分後に追加される誤差は $O(\eta_n/n)$。実際、指数の誤差は $O(\eta_n x^4/n)$ に $O(1+x^2)$ を掛け、位相の誤差は $O(\eta_n x^5/n^{3/2})$ に $O(1+\sqrt n/x)$ を掛けてガウス積分すればよい。これで証明が終わる。

### 系　主極限が存在する必要十分条件

第三絶対モーメントが有限なら、$\sqrt n\,\Delta_n$ が収束するのは **$2\lambda/h\in\mathbb Z$ のとき、かつそのときに限る**。実際、$\alpha$ が有理なら $g$ は周期的で 0 をとるため、収束には常に 0 であることが必要十分である。$g=0$ は $u=0,1/2$ に限る。$\alpha$ が無理なら常に $g=1-2\{n\alpha\}$。収束すると隣接する小数部分の差が 0 に近づくが、差は $\{\alpha\}$ と $\{\alpha\}-1$ の二値しかとらない。これは矛盾である。

## 7　反例と数値による照合

### 平均 0 でも優勢な側が入れ替わる例

$X=-1$ を確率 $2/3$、$X=2$ を確率 $1/3$ でとると、$E X=0$, $\sigma^2=2$, $E X^3=2$ である。最大格子幅は 3 で、$u=\{-n/3\}$。従って $n$ を 3 で割った余りに応じて

$$
\sqrt n\,\Delta_n \longrightarrow
\begin{cases}
-1/(6\sqrt\pi)& n\equiv0\pmod 3,\\
-2/(3\sqrt\pi)& n\equiv1\pmod 3,\\
\phantom{-}1/(3\sqrt\pi)& n\equiv2\pmod 3.
\end{cases}
$$

第三モーメントが正でも、最後の部分列では正の側が優勢になる。なお $\alpha=1/2$ では主項の揺れは消えるが、$f$ は $-1/6$ と $1/12$ を交互にとるため、$a\ne0$ なら次項が偶奇に依存する。原点を含む格子で $m_3=0$ の場合は、定理 2 の $L(0)=m_5/(20v^2)$ が最初の候補になる。

### サイコロの有限計算

$P(z)=\sum_k36P(X=k)z^{k+6}$、$p_j=[z^j]P$、$c_k=[z^k]P^n$ とする。$P(P^n)'=nP'P^n$ の係数を比較すると、$p_0=1$ なので

$$
c_0=1,\qquad k c_k=\sum_{1\le j\le\min(11,k)} ((n+1)j-k)p_jc_{k-j}.
$$

これにより直前の 11 係数だけを保持し、全係数を整数で順に計算できる。各除算で余りが 0 であること、全係数の和が $36^n$ であることを検査した。$k=6n$ を除き、左右の和を引いた後で初めて小数に変換した。

| $n$ | $\sqrt n\,\Delta_n$ | $n(\sqrt n\,\Delta_n-C_0)$ |
|---:|---:|---:|
| 4 | $-0.00015836953208$ | $-0.00883795565639$ |
| 32 | $0.00211180354001$ | $0.00194189305602$ |
| 100 | $0.00207013509316$ | $0.00190157111467$ |
| 1,000 | $0.00205300395606$ | $0.00188457404521$ |
| 10,000 | $0.00205130766974$ | $0.00188287723171$ |
| 極限 | $0.00205111938201$ | $0.00188268873024$ |

最終列は次項の係数に近づく。数値は解析的な証明と独立の照合である。

## 8　Lean で剰余を一様に評価する方法

第 5 節と第 6 節では領域を $x=n^{1/12}$ で切って説明した。Lean では指数の減衰を一部残して Taylor 展開することで、原点の固定近傍内の **全ての $x$ を一度に** 扱った。ここではコードと同じ記号 $r=-v/2<0$ を使う。第 2 節の絶対値 $r$ とは別の定数である。

### 対数の二つの剰余を区別する

$k=0,1,2$ はそれぞれ第三・第五・第七絶対モーメントの存在に対応する。$Y$ の法を $\mu$ とすると、Mathlib の特性関数の Taylor 公式を使って原点近くで次の表示を得る。

$$
\begin{aligned}
\operatorname{Re}\log\psi(t)&=t^2 A(t),&
 A(t)&=r+d t^2+t^{2k} U(t),\\
\operatorname{Im}\log\psi(t)&=t^3 B(t),&
 B(t)&=a+b t^2+t^{2k} V(t).
\end{aligned}
$$

$U,V$ は 0 で右連続であり、$k<2$ なら $U(0)=V(0)=0$ である。$k=0$ では $d,b$ は任意の固定係数でもよい。その違いは原点で消える $U,V$ に吸収される。コードで定義された四次・五次の積分に有限性は要求しない。第三モーメントの定理では最後に $1/n$ を含む項をまとめて消去する。

この表示を導くには $z=\psi(t)-1=O(t^2)$ に対して $\log(1+z)=z-z^2/2+z^3/3+O(|z|^4)$ を適用する。残差は $O(t^8)=o(t^7)$。実部を $t^2$、虚部を $t^3$ で割ると、どちらにも四次以上の剰余が残る。これが [MomentsTaylor.lean](AntiInductiveDice/MomentsTaylor.lean) と [LogTaylor.lean](AntiInductiveDice/LogTaylor.lean) の役割である。

### 格子のずれを位相に入れる

$x^2=nt^2$, $W=x^2 B(t)-u$ と置く。$\operatorname{sinc} z=\sin z/z$ は 0 で 1 とする。第 4 節の実部・虚部を組み直すと、積分核は次の形になる。

$$
H_{n,u}(t)
=e^{r x^2/2} e^{(A(t)-r/2)x^2}
\bigl(\epsilon\cos(tW)+t w(t) W \operatorname{sinc}(tW)\bigr).
$$

$A(t)\to r<0$ なので、第 2 の指数とその展開中心はどちらも非正である。そこで $p,q\le0$ における

$$
|e^p-e^q-e^q(p-q)|\le(p-q)^2
$$

を使う。この不等式は $1+y\le e^y$ を $y=\pm(p-q)$ に適用すれば従う。位相の方も、全実数 $y$ で $|\cos y-(1-y^2/2)|\le y^4$ と $|\operatorname{sinc}y-(1-y^2/6)|\le y^4$ が使える。$t w(t)$ には $\operatorname{sinc}(t/2)$ を掛けて $2\cos(t/2)$ に戻すと、分母を消して評価できる。

[Uniform.lean](AntiInductiveDice/Uniform.lean) の Bound は $|f|\le(2+x^2)^m g$ が、ある一つの自然数 $m$ と $t$ のある右近傍で、全 $x$、全 $0\le u<1$ について成立することを表す。Jet は $f=f_0+t^2 f_1+$ 剰余を保持し、加減乗算と指数・余弦・sinc の合成でこの性質を保存する。[Smooth.lean](AntiInductiveDice/Smooth.lean) で上の不等式を証明し、[Profile.lean](AntiInductiveDice/Profile.lean) で組み合わせた。

### 一様評価の結論

$P_0=g+2ax^2$ とし、第 6 節の $1/n$ の係数を $x^2P_1$ と書く。すると uniform_taylor は、ある $m$ と 0 で右連続な $\ell$ について

$$
 n^k\left| H_{n,u}(t) -
 e^{r x^2}\left(P_0+\frac{x^2}{n}P_1\right)\right|
 \le (2+x^2)^m (x^2)^k e^{r x^2/2}\ell(t)
$$

を証明する。具体的には $\ell(t)=t^{4-2k}+|U(t)|+|V(t)|$ ととれる。$k<2$ では $\ell(0)=0$ なので優収束を、$k=2$ では有界性と積分のノルム評価を使う。これで $o(1),o(n^{-1}),O(n^{-2})$ の違いが一つの議論から出る。

遠方 $t\ge\delta$ では $n^k\le (x^2/\delta^2)^k$。最大格子幅の仮定からコンパクト区間上で $|\psi(t)|\le\exp(-ct^2)$ となる $c>0$ が存在する。$x\ge\pi\sqrt n$ では実際の核を 0 に延長し、近似式の裾も積分に含める。詳細は [Domination.lean](AntiInductiveDice/Domination.lean)、[FourierDCT.lean](AntiInductiveDice/FourierDCT.lean) にある。

## 9　最終定理と確率の定義

### サイコロ

[DiceExpansion.lean](AntiInductiveDice/DiceExpansion.lean) の diceLaw は、面番号の直積上の計数測度を 36 で割り、差 $B-A$ で押し出した確率測度である。その特性関数と元の phi の一致、モーメント、必要な絶対可積分性、遠方評価を証明した。最後に元の H_integral と difference_eq_wins を使って、勝率 probA, probB そのものについて次を得た。

- win_gap_limit は $\sqrt n\,\Delta_n\to C_0$ を既存の評価から直接示す。
- win_gap_second_limit は $n(\sqrt n\,\Delta_n-C_0)\to C_1$ を示す。
- win_gap_two_terms と win_gap_remainder はそれぞれスケール後とスケール前の剰余を抑える。後者は、ある $C>0$ について十分大きな全 $n$ で $|\Delta_n-C_0/\sqrt n-C_1/(n\sqrt n)|\le C/(n^2\sqrt n)$ という定理である。$C$ や開始点の数値を指定する定理ではない。

### 一般の格子分布

[SumLaw.lean](AntiInductiveDice/SumLaw.lean) で独立和の分布を $\mu^{*0}=\delta_0$, $\mu^{*(n+1)}=\mu^{*n}*\mu$ と定義する。gap はこの測度の正半直線と負半直線の確率の差である。支持条件は「ほとんど至る所」の条件で書き、全てのより大きい格子幅と全ての平行移動を排除する。単位格子で $|\psi(t)|=1$ なら、平均方向に射影した単位複素数の実部がほとんど確実に 1 となる。従って台は幅 $2\pi/t$ の格子に乗り、$0<t\le\pi$ では矛盾する。

[Inversion.lean](AntiInductiveDice/Inversion.lean) は $1+4|x-u|$ を可積分な上界にして Fubini の定理を適用する。有限台という仮定は使わない。[Span.lean](AntiInductiveDice/Span.lean) は $x\mapsto x/h$ が畳み込みと可換で、勝率差を保ち、$j$ 次モーメントを $h^j$ で割ることを示す。以下は名前空間 AntiInductiveDice.Edge の定理である。

| 定理 | 絶対モーメント | 結論 |
|---|---|---|
| Lattice.leading | 第三 | 元の単位での主項と $o(1)$ |
| Lattice.convergence | 第三 | 極限が存在することと $2\lambda/h\in\mathbb Z$ の同値性 |
| Lattice.second | 第五 | 主項を引き $n$ を掛けた後、ずれに依存する次項との差が 0 に収束 |
| Lattice.two_terms | 第七 | $\sqrt n\,\Delta_n$ の二項近似の誤差が $O(n^{-2})$ |

収束条件の Lean 証明は [Period.lean](AntiInductiveDice/Period.lean) にある。$g(u_n)+2n\alpha$ は整数だから、$g(u_n)$ が収束すれば $g(u_{n+1})-g(u_n)+2\alpha$ は $2\alpha$ に収束する整数列である。整数全体は実数の閉集合なので $2\alpha$ も整数である。逆に $2\alpha$ が整数なら常に $g(u_n)=0$ となる。

[検証記録と再現手順](VERIFY-ASYMPTOTICS.md) にビルド、公理、証明経路と独立再検証をまとめた。
