# LP-002：Erdős #796 の有限最適化をクリーク探索に置換する

基準: [2e9f951b](https://github.com/Masahiro705/lean-problems/commit/2e9f951b68399dafea873332413577fd4e6a8592)。
最終定理、有限得点の定義、無限の Γ、誤差保証のカットオフを変更しない。

## 1. 数学的な同値

元の有限最適化は $U_j\subseteq [1,j]$ をすべて組み合わせ、各組 $(U_i,U_j)$ の積の**順序対**の個数がどの積についても2以下、という条件に従う。対角 $i=j$ も含める。

親集合族 K は $[1,J]$ の部分集合の有限集合であり、すべての親が自己・相互に適合する（自己ループの条件も含む）。その最大トレースのサイズを

```
profile(K,j) = max { |A ∩ [1,j]| : A ∈ K ∪ {∅} }
```

とする。各 j について最大トレースを実現する親の交わりを選ぶと、親の部分集合であるため積の重複度は増えず、適合する家族になる。逆に任意の適合家族 $U_0,\ldots,U_J$ の像を K とすれば、最大トレースは各 (U_j) 以上の大きさになる。重みと末尾補正が非負なので、得点は減らない。

[Envelope.lean](Gamma796/Envelope.lean) の `poolOptimum_eq` は両方の不等式により、親集合の最適得点が元の `Enumeration.optimum J` と一致することを証明する。この定理は J=0 の負の得点も含む。存在性のための非計算的な親選択と、実際の有理数評価は分離する。

## 2. 枝刈りと素数分離

[EnvelopeSearch.lean](Gamma796/EnvelopeSearch.lean) は、選んだ親集合 K と残り候補 R を持つ分枝探索を行う。候補 a を採用した分枝では、R のうち a と両立するものに絞る。採用しない分枝も探索する。残り候補が互いに適合しない場合でも、K と R 全体の最大トレース得点は全ての候補完了形の上界となる。この値が現時点の最高得点以下なら探索しなくてよい。候補リスト長が再帰ごとに減る。燃料は最初の候補数である。

- `search_le`：状態の適合性と初期得点の上界から、探索結果が最適値を超えない。
- `search_complete`：任意の適合する完了形の得点が探索結果以下。枝刈り・採用・不採用の各場合をカバーする。
- `boundScore_eq`：残り候補の和集合を Finset に変換・重複除去する代わりにリスト上で最大値を集約しても同じ上界。

[EnvelopePrimes.lean](Gamma796/EnvelopePrimes.lean)：$J/2<p\le J$ の素数 p は ([1,J]) 内で自分自身しか割らない。その素数を両方の親に加えた新しい積に p が現れるなら相手の因数は一意、向きは高々二通り。p が割らない積の表現は追加前から存在したものだけである。従ってこのような素数を全親に入れても適合性は保たれ、得点は減らない。残りの整数の部分集合だけから親候補を直接生成する。ここでの削減は cutoff J に限る。

[EnvelopeFastPair.lean](Gamma796/EnvelopeFastPair.lean) は既存の二ビット集合走査 `scan` に完全性を加え、`fastPair_iff` で元の適合判定と同値であることを証明する。隣接判定の左右対称性により二回の走査は不要。

最終的に `fastOptimum_eq` は**すべての自然数 J** で元の最適値に一致する。`approx_eq`、`approx_spec`、`secondOrderApprox_eq_reference` により旧来の有理数計算と誤差評価へ直接接続する。旧全探索は独立な参照仕様として残す。

## 3. 実測（同じ出力を返す前後比較）

Lean 4.37.1、Mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf、Linux x86-64、AMD EPYC 9V74、9 visible CPUs、RAM 9.7 GiB、同一プロセスの `lean --run` 上で実測。固定済みの依存ライブラリを使用し、旧 `Enumeration.optimum` と新 `Envelope.fastOptimum` の出力を比較してからウォームアップし、順番を毎回反転して測定。各試行は値計算と同じ期待値との比較を含む。プロセス起動、Lean のソースコンパイル、外部依存の取得は除外。単一プロセス内なので各関数のCPU時間・最大RSSは分離していない。

| J | 正確な値 | 試行 | 旧実時間中央値 | 新実時間中央値 | 比率 |
|---:|---:|---:|---:|---:|---:|
| 4 | 0 | 7 | 209.444 ms | 0.654 ms | 約320倍 |
| 5 | 0 | 3 | 12.501 s | 0.990 ms | 約12,628倍 |

[全実測行](benchmarks/envelope-lean.csv)。ペア比率の中央値も J=4 は318.51倍、J=5 は12628.27倍。前後の同じ有限カットオフであり、全証明ビルドの速度比較ではない。J=5 は旧全探索が長いため3回。J≥6 の旧 Lean 参照実行について同条件の実測は行っていない。新方式の実行値は [CheckEnvelope.lean](scripts/CheckEnvelope.lean) で確認できる。追加実行では J=6 の 1/6、J=9 の 17/72、J=12 と J=14 の 4/15 も確認した（[新方式のみの記録](benchmarks/envelope-lean-fast-only.txt)、監査と並行実行されたため比較性能の測定には使わない）。J=16 までの一連のLean実行は120秒の制限で J=16 の出力前に打ち切った。

再現:
```sh
lake build Gamma796.EnvelopePrimes
lake env lean --run scripts/BenchEnvelope.lean 4 7
lake env lean --run scripts/BenchEnvelope.lean 5 3
lake env lean --run scripts/CheckEnvelope.lean 9
```

比較用の [独立Python試作](search/envelope_probe.py) は J=6 の同じ有限得点 1/6 を 4.628秒→0.319ms（3ペア、候補の組2,097,152に対し25親候補・3探索ノード）で計算した。J=16 は19/60（4,049候補、10,415ノード、3.19秒）で新方式のみ実行した。[Pythonの生データ](benchmarks/envelope-python.txt) は別の言語・実装であり、Lean の速度比ではない。探索順序・上界集約方法も異なる。再現は `python3 search/envelope_probe.py --compare 6 --runs 3 --skip-large`。この改善を、任意精度を現実的な時間で評価できることや無限の Γ の厳密値の確定と混同しない。
