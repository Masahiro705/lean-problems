# Erdős #796 の変分定数 Γ

[![Lean 4.37.1](https://github.com/Masahiro705/lean-problems/actions/workflows/erdos796.yml/badge.svg?branch=main)](https://github.com/Masahiro705/lean-problems/actions/workflows/erdos796.yml)

[Erdős #796](https://www.erdosproblems.com/796) の二次項に現れる変分定数を、有限証明書から調べる Lean プロジェクト。上流である Rishikesh Gajjala の [75 モジュールの証明](https://github.com/rishigajjala/erdos-796-lean/tree/37f72e245ffec2bc31326d2388547f05ab02f13c) から、Γ に必要な依存先 16 本を Lean / Mathlib 4.37.1 に移植した。新しい結果は [Gamma796](Gamma796/) にまとめた。

## 主結果

$$
\boxed{\frac{99669818685162109}{157219998774599250} < \Gamma < \frac{31}{8}}
$$

左端は約 0.6339512750、右端は 3.875。上流の区間は $4/15\leq\Gamma<13$。新しい区間の両端とも厳密不等号である。[上下界の定理](Gamma796/Bounds.lean) と [4.37.1 での検証記録](https://github.com/Masahiro705/lean-problems/actions/runs/52569157353) を参照。

有限最大値を $L_J$ とすると、すべての $J$ で $L_J<\Gamma$ だが、ある無限の適合族が $\Gamma$ を達成する。さらに、各項を有限の有理数計算で求められる級数

$$
\Gamma=\sum_{k=0}^{\infty}(L_{k+2}-L_{k+1}),\qquad
0<\Gamma-L_{n^6+1}\le \frac6n+\frac9{2n^2}+\frac1{n^3}\quad(n\ge1)
$$

を得た。これは誤差保証付きの実数の指定を与える。閉形式、桁数の多い数値、最適な無限族の明示式は未決定。探索結果の大域最適性や文献上の優先権は主張しない。

## 対象と範囲

元の問題は $A\subseteq[1,n]$ について、各整数の表示 $ab$ を $a<b$ だけで数え、どの整数も高々 2 表示になる最大の $|A|=g_3(n)$ を問う。上流の [FullProof.lean](https://github.com/rishigajjala/erdos-796-lean/blob/37f72e245ffec2bc31326d2388547f05ab02f13c/Erdos796/FullProof.lean) は二次項の定数を $1+M+\Gamma$ と与える。$M$ は Meissel–Mertens 定数。

ここで扱う [Γ の定義](Erdos796/Core.lean) は上流と同じ。$U_j\subseteq[1,j]$ とし、**すべての** $i,j,m$ について $U_i\times U_j$ 内の $uv=m$ を満たす**順序対**を、対角も含めて高々 2 個とする。$i=j$ も含む。この適合条件のもとで、収束する次の和の上限が Γ である。

$$
e_j=|U_j|-1-\pi(j),\qquad F(U)=\sum_{j\ge1}\frac{e_j}{j(j+1)}.
$$

このプロジェクトのビルド範囲は Γ の解析である。上流の構造的帰着、素数定理、半素数の漸近式など残り 59 モジュールの 4.37.1 への移植と再検証は含まない。したがって、このビルド単独で $g_3(n)$ の漸近定理全体を再検証したとはいえない。上流由来のファイルの出典は [NOTICE](NOTICE) と [LICENSE](LICENSE) を参照。移植、追加証明、探索と文書は AI 支援により作成した。

## 再現方法

リポジトリのルートから実行する。elan と Python 3.10 以上を使う。Lean は `lean-toolchain`、Mathlib は [v4.37.1 のコミット](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) に固定している。

```sh
cd Erdos796
lake exe cache get
bash audit.sh
python3 scripts/upper.py
(cd search && python3 -m unittest -v && python3 search.py check J*.json --expanded)
```

[audit.sh](audit.sh) はソース中の未証明箇所や独自公理などを検査し、全追加証明と回帰テストをビルドする。[Audit.lean](Audit.lean) を `--trust=0` で実行し、列挙した全定理の公理依存が `propext`、`Classical.choice`、`Quot.sound` の範囲内かを検査する。有限計算は `decide +kernel` で確認する。Python の出力は Lean の仮定に入らない。

短い例だけなら `lake build Gamma796.Witness25`、有限最大値の理論だけなら `lake build Gamma796.Series`、すべての公開結果は `import Gamma796` で使える。

## 研究の順序と Lean の入口

各宣言名には `Erdos796.` を付ける。

| 段階 | 到達点 | 主要な宣言 |
|---|---|---|
| 1 | $J=25$ の指定証明書から $283/700\le\Gamma$ | [lower25](Gamma796/Witness25.lean) |
| 2 | 任意の有限族に対する判定の必要十分性と、無限和への接続 | [FiniteCertificate.verify_iff、sound](Gamma796/Checker.lean) |
| 3 | 15 親集合、$J=150$ の探索例と、素数平方による追加改善 | [lower150](Gamma796/Witness150.lean)、[lower_improved](Gamma796/Bounds.lean) |
| 4 | $729$ までの乗法的な被覆と積分評価による上界 | [Gamma_lt_31_div_8](Gamma796/NumericUpper.lean) |
| 5 | 有理数級数、誤差保証、一意性 | [Enumeration.Gamma_eq_series、eq_Gamma_iff](Gamma796/Series.lean) |
| 5 | 無限最大化族の存在と、すべての最大化族の制約 | [Gamma_attained_by_limit、maximizer_excess_hits](Gamma796/Attain.lean) |

[証明の要点と次の研究課題](RESEARCH.md) に数学的な理由を、[探索の手引き](search/README.md) に各候補のデータと探索手順を記した。

## 新しい証明書を試す

次の例では保存済みデータから Lean ファイルを生成し、別個に検証する。新規データも同じ JSON 形式で与えられる。巨大な入力ではメモリと検証時間に注意する。

```sh
lake build Gamma796.Fast
python3 search/emit_lean.py search/J055.json > Candidate.lean
lake env lean --trust=0 Candidate.lean
```

`FiniteCertificate.verify` はカットオフ、族、主張する有理数を受け取る完全な判定器。[Fast.lean](Gamma796/Fast.lean) は親集合の全積を一度ずつ走査する十分条件を証明する。親集合を共有する表現では、使わない元まで検査するため、親の検査に失敗しても制限した族が適合する場合がある。各添字を一行に展開すればこの差はなくなる。
