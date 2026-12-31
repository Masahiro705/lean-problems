#!/usr/bin/env bash
# Run from the project directory with lake env bash audit.sh [theory|full].
set -euo pipefail
cd "$(dirname "$0")"
mode=${1:-full}
[[ "$mode" == theory || "$mode" == full ]] || exit 2
lean --version | grep -F 'version 4.34.1,'
python3 - <<'PYIMPORTS'
from pathlib import Path
import re
for path in [*Path("S4Lean").glob("*.lean"), *Path(".").glob("*.lean")]:
    src = path.read_text()
    for name in re.findall(r"^(?:public )?(?:meta )?import (\S+)", src, re.M):
        if name.split(".")[0] not in {"Init", "Mathlib", "Sigma4", "S4Lean", "Certificate"}:
            raise SystemExit(f"Unexpected source import {name} in {path}")
PYIMPORTS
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

build_units() {
    local m flags
    for m in "$@"; do
        echo "Checking $m"
        flags=()
        case "$m" in LucasTest|Core|Decode) flags=(-c "$out/$m.c");; esac
        lean -j2 -o "$obj/S4Lean/$m.olean" "${flags[@]}" "S4Lean/$m.lean"
    done
}
audit_roots() {
    local stage=$1 file=$2
    lean --trust=0 "$file" | tee "$out/$stage.log"
    python3 audit_axioms.py "$stage" "$out/$stage.log"
}
replay() {
    local stage=$1
    shift
    con-leche --verified --jobs=2 --olean --search-path="$LEAN_PATH" "$@" 2>&1 |
        tee "$out/$stage-replay.log"
    grep -Eq 'accepted [0-9]+ declarations \(--verified\)' "$out/$stage-replay.log"
}

build_units Local Shift Theta Comparison Products &
family=$!
build_units LucasTest Core Decode Compute Lucas Geometry Triple Repeated Prediction
wait "$family"
build_units Packed
audit_roots theory Audit.lean
mapfile -t roots < <(awk '/^#print axioms / {print "--constant="$3}' Audit.lean)
replay theory "${roots[@]}" S4Lean.Packed
if [[ "$mode" == theory ]]; then exit 0; fi

# Each run builds the evaluator and the tables from scratch.
gcc -O3 -fPIC -DLEAN_EXPORTING -I"$prefix/include" -shared \
    "$out/LucasTest.c" "$out/Core.c" "$out/Decode.c" -o "$out/libS4Lean_Decode.so"
g++ -O3 -std=c++20 encode.cpp -o "$out/encode"
cat data/chunks/w??? > "$out/weighted.txt.zst"
(cd "$out" && sha256sum -c "$OLDPWD/data/input.sha256")
zstd -qdc "$out/weighted.txt.zst" | "$out/encode" "$out/matrix.bin" "$out/primes.bin"
(cd "$out" && sha256sum -c "$OLDPWD/data/packed.sha256")
python3 recheck.py "$out/matrix.bin" "$out/primes.bin" >"$out/recheck.log" &
numbers=$!
python3 embed.py "$out"
export LEAN_PATH="$out:$LEAN_PATH"
(
    cd "$out"
    for file in Certificate/Block*.lean Certificate/Data.lean; do
        echo "Embedding $file"
        lean -j2 -o "${file%.lean}.olean" "$file"
    done
)
build_units Concrete
audit_roots concrete ConcreteAudit.lean
replay concrete --constant=Sigma4.sigma_four_of_check S4Lean.Concrete
wait "$numbers"
cat "$out/recheck.log"
echo 'Evaluating the entire certificate with Lean native_decide'
lean -j2 --plugin="$out/libS4Lean_Decode.so" -o "$obj/S4Lean/Evaluation.olean" S4Lean/Evaluation.lean
lean -j2 -o "$obj/Sigma4.olean" Sigma4.lean
audit_roots final FinalAudit.lean
# The module checker trusts imports. The concrete implication above is
# replayed transitively. The native result is not a con-leche primitive.
replay final --module Sigma4
grep -F 'accepted 2 declarations (--verified)' "$out/final-replay.log"
