# ガウスの第四証明（原典 §32–33）

原典 [Summatio quarundam serierum singularium](https://la.wikisource.org/wiki/Summatio_quarundam_serierum_singularium#32.) の証明に従い、相異なる二素数だけでなく任意の有限素数集合を扱う。

## 1. 正確な符号付きガウス和

正の奇数 N に対して

$$G(a,N)=\sum_{x=0}^{N-1}e^{2\pi i ax^2/N}.$$

特に Gauss の積公式から

$$G(1,N)=i^{((N-1)/2)\bmod 2}\sqrt N.$$

単に二乗を計算するだけでは符号が決まらない。ここではガウスの積公式を証明し、各正弦の正値性から符号を決定する。Lean では `ZMod.quadGaussSum_one_of_odd_eq_I_pow`。この部分は DeepMind の既存実装の該当部分を使用する。

## 2. 素数での二次指標による捻り

素数 p と p で割れない整数 a に対し、各値 y が a x² として何回現れるかは 1 + (ay | p) である。したがって加法指標の総和が 0 になることおよびルジャンドル記号の乗法性から

$$G(a,p)=(a\mid p)G(1,p).$$

これに相互法則は不要である。`GaussFourth.prime_twist` では TauCeti の平方根個数の補題を数学的に最小限の形に移植し、捻りを直接導く。

## 3. 中国剰余定理による捻った積分解

互いに素な正整数 m,n に対し

$$x=n u+m v\pmod{mn}$$

は u mod m、v mod n から x mod mn への全単射である。

$$\frac{a x^2}{mn}
=\frac{an u^2}{m}+\frac{am v^2}{n}+2auv.$$

最後の項が整数なので

$$G(a,mn)=G(an,m)G(am,n).$$

係数 a を固定して 1 にするのではなく、任意の整数を残すことによって、素数集合についての帰納法を自然に行える。局所係数が 1 ではない（相補積である）ことが重要である。

## 4. 原典 §32

相異なる奇素数の集合 P に対し N=∏p、m を p≡3 mod 4 となる素数の個数とする。上の積分解を任意の有限集合に拡張して

$$G(1,N)=\prod_{p\in P}G(N/p,p)
=\left(\prod_{p\in P}(N/p\mid p)\right)i^m\sqrt N.$$

一方 N≡(-1)^m mod 4 であるから

$$G(1,N)=i^{m\bmod 2}\sqrt N.$$

正の平方根と 0 でない i^m を消去すれば

$$\prod_{p\in P}(N/p\mid p)=(-1)^{\lfloor m/2\rfloor}
=(-1)^{m(m-1)/2}.$$

`GaussFourth.section32` がこの主張そのものである。素数は部分型により、相異なることは Finset により保証される。原典の例 N=3×5×7×11=1155 における相補積のルジャンドル記号 (+1,+1,+1,−1) も独立に平方の存在／不存在として確認している（`original_example`）。

## 5. 原典 §33

二つの素数に特殊化して

$$(q\mid p)(p\mid q)=(-1)^{((p-1)/2)((q-1)/2)}.$$

`section33` は実際に `section32` の証明に依存する。`quadratic_reciprocity` はよく知られる指数表示を与える。

## Appendix

[既存の関連リポジトリと今回の改良点](APPENDIX.md)。ガウス和の評価そのものは既存実装を尊重して再利用し、任意の有限素数積に対する歴史的な主張、局所の捻り、相互法則に循環依存しないことを明示的な証明経路として追加した。Mathlib 以外の外部ライブラリを実行時・ビルド時依存にはしていない。
