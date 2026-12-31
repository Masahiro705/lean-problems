#!/usr/bin/env bash
# Run from the project directory with lake env bash audit.sh [theory|full].
set -euo pipefail
cd "$(dirname "$0")"
mode=${1:-full}
[[ "$mode" == theory || "$mode" == full ]] || exit 2
lean --version | grep -F 'version 4.34.1,'
python3 prepare.py
src=$(realpath "${SIGMA4_SOURCE:-build/upstream}")
mkdir -p build
out=$(mktemp -d "$PWD/build/check.XXXXXXXX")
obj="$out/objects"
mkdir -p "$obj/S4Lean"
echo "Building in $out"
prefix=$(lean --print-prefix)
# Exclude previous local builds. There must be just one root for S4Lean.
dep_path=$(printf '%s\n' "$LEAN_PATH" | tr : '\n' |
  awk -v own="$PWD/.lake/build/lib/lean" -v lib="$prefix/lib/lean" \
    'NF && $0 != own && $0 != ".lake/build/lib/lean" && $0 != lib && !seen[$0]++' |
  paste -sd: -)
export LEAN_PATH="$obj:$dep_path:$prefix/lib/lean"
for m in Charges Core Arithmetic Sparse Compute Prices Pratt PrimeTable Weights \
         Moment2 Quadratic Sound Budget Mask Forest Selection Checker Packed; do
    echo "Checking $m"
    flags=()
    if [[ "$m" == Charges || "$m" == Core ]]; then flags=(-c "$out/$m.c"); fi
    lean -j2 -o "$obj/S4Lean/$m.olean" "${flags[@]}" "S4Lean/$m.lean"
done
lean --trust=0 Audit.lean | tee "$out/theory.log"
python3 audit_axioms.py theory "$out/theory.log"
mapfile -t constants < <(awk '/^#print axioms / {print "--constant="$3}' Audit.lean)
con-leche --verified --jobs=2 --olean --search-path="$LEAN_PATH" \
    "${constants[@]}" S4Lean.Packed
if [[ "$mode" == theory ]]; then exit 0; fi

# The plugin compiles precisely the definitions used by the implication.
gcc -O3 -fPIC -DLEAN_EXPORTING -I"$prefix/include" -shared \
    "$out/Charges.c" "$out/Core.c" -o "$out/libS4Lean_Core.so"
bash "$src/verify.sh" restore
raw="$src/work/forest"
tools="$src/lean/S4Lean"
g++ -O3 -std=c++20 "$tools/pack.cpp" -lgmpxx -lgmp -o "$out/pack"
g++ -O3 -std=c++20 "$tools/pratt.cpp" -o "$out/pratt"
"$out/pack" "$raw/bases.p64" "$raw/factors.rows" "$raw/selection.groups" "$out/proof.bin"
"$out/pratt" "$raw/bases.p64" "$out/pratt.bin"
(cd "$out" && sha256sum -c "$src/records/lean-inputs.sha256")
python3 recount.py "$out/proof.bin"
python3 "$tools/encode.py" "$out" "$out/Certificate"
export LEAN_PATH="$out:$LEAN_PATH"
(
    cd "$out"
    for file in Certificate/Block*.lean Certificate/Data.lean; do
        echo "Embedding $file"
        lean -j2 -o "${file%.lean}.olean" "$file"
    done
)
echo 'Evaluating the actual certificate with native_decide'
lean -j2 --plugin="$out/libS4Lean_Core.so" -o "$obj/S4Lean/Evaluation.olean" S4Lean/Evaluation.lean
lean -j2 -o "$obj/Sigma4.olean" Sigma4.lean
lean --trust=0 FinalAudit.lean | tee "$out/final.log"
python3 audit_axioms.py final "$out/final.log"
