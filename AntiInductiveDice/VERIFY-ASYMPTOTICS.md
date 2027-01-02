# 勝率差の二項展開と格子分布の検証記録

[従来の全試行回数に関する証明](https://github.com/Masahiro705/lean-problems/tree/7883f8d4c73331143c133613f76d18a9e7ff1740/AntiInductiveDice) に、勝率差の漸近定理とその証明を追加した。[日本語解説](ASYMPTOTICS-JA.md) の第 8、9 節では、一様剰余評価と最終定理を Lean のファイルに対応させている。

監査対象は [Audit.lean](Audit.lean) に列挙した公開定理である。公開定理の一覧をソースと照合し、Lean の公理報告を検査する。さらに型、証明本体、不透明な定義、再帰子の規則をたどって依存先を検査する。これとは別に、最終定理の証明本体からどの補題へ実際に到達するかを [Reachability.lean](scripts/Reachability.lean) で調べた。例えば次の二つの経路を検査する。

- サイコロの勝率差の剰余評価から、既存の Fourier 積分表示と特性関数の Taylor 展開へ。
- 一般格子の二項展開から、最大格子幅による特性関数の評価、符号の反転積分、一様 Taylor 評価へ。

最後に leanexport で全ての対象定理をまとめて書き出し、各証明本体が出力に含まれることを確認してから con-leche で再検証する。到達可能な宣言数と検査器が受理した宣言数は、集計手順が異なる。

## 再現方法

Linux x86_64 で elan、curl、zstd、Python 3 を用意し、このファイルと同じディレクトリから実行する。Lean は 4.37.1、Mathlib は 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf を使用する。ライブラリ本体やコンパイラは同梱していない。

```bash
set -euo pipefail
lean --version
mapfile -t mods < <(awk '/^import Mathlib\./ {print $2}' AntiInductiveDice/*.lean | sort -u)
lake exe cache get "${mods[@]}"
lake --log-level=error build AntiInductiveDice
python3 scripts/asymptotics.py
```

独立再検証には元の CI と同じ検査器を使う。次の取得は未導入の場合だけ行う。

```bash
mkdir -p checker
curl --retry 3 -fsSL https://github.com/leanprover/lean4/releases/download/v4.38.0-rc2/lean-4.38.0-rc2-linux.tar.zst |
  tar --zstd -xOf - lean-4.38.0-rc2-linux/bin/con-leche > checker/con-leche
echo 'ffc7a69740a5c2c53a9a580221adf0b5cb3ce405679e312a356e42f16492a621  checker/con-leche' | sha256sum -c -
chmod +x checker/con-leche
export PATH="$PWD/checker:$PATH"
bash audit.sh
```

## 実行結果（2027 年 1 月 2 日、日本時間）

- Lean 4.37.1 で全 7,735 ジョブが成功した。
- 公開 174 定理（従来の 84 定理と今回の 90 定理）について `--trust=0` で公理を監査した。使用した公理は `propext`、`Classical.choice`、`Quot.sound` の範囲内である。`sorry` や計算結果を公理として採用する手法は使っていない。
- 5,662 件のインポート、51,602 件の到達可能な宣言、33 本の証明経路を確認した。
- con-leche 4.38.0-rc2 の `--verified` で、174 定理から書き出した 50,351 宣言を全て受理した。読み込みを含む所要時間は 59.0 秒、最大常駐メモリは 3.40 GiB だった。
- 独立な 2 通りの畳み込みと微分漸化式を 1～128 回で照合した。さらに微分漸化式で 300、1,000、3,000、10,000 回の勝敗数の差を整数で計算した。これらの計算は証明の仮定には含まれない。

[ビルド・公理監査・依存関係検査・独立再検証のログ](verification-asymptotics/audit.log) からは検査器と一時ファイルの絶対パスを省いた。[証明経路の一覧](verification-asymptotics/paths.tsv) と [数値照合の結果](verification-asymptotics/numeric.log) も参照されたい。
