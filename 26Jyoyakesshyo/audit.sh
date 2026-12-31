#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=.lake/jyoya-audit
mkdir -p "$out"
awk '$1=="#print" && $2=="axioms" {print $3}' Audit.lean > "$out/roots.txt"
names=()
while read -r name; do names+=("$name"); done < "$out/roots.txt"
finals=(Jyoya.Problem1.solution Jyoya.Problem2.solution Jyoya.Problem3.full
        Jyoya.Problem4.solution Jyoya.Problem5.solution Jyoya.Problem6.solution)
[[ "${names[*]:0:6}" == "${finals[*]}" ]] ||
  { echo 'Expected all six final theorems first in Audit.lean' >&2; exit 1; }
echo "Auditing ${#names[@]} theorem roots"

axioms() {
  lake env lean --trust=0 -DautoImplicit=false Audit.lean | tee "$out/axioms.log"
  python3 - "$out/axioms.log" "${names[@]}" <<'PY'
import pathlib, re, sys
log = pathlib.Path(sys.argv[1]).read_text()
for name in sys.argv[2:]:
    match = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", log)
    if not match:
        raise SystemExit(f"Missing axiom report for {name}")
    extra = set(map(str.strip, match[1].split(","))) - {"propext", "Classical.choice", "Quot.sound"}
    if extra:
        raise SystemExit(f"Unexpected axioms for {name}: {sorted(extra)}")
PY
}

graph() {
  lake env lean --run scripts/Reachability.lean "${names[@]}" > "$out/reachable.tsv" ||
    { tail -25 "$out/reachable.tsv" >&2; exit 1; }
  awk -F '\t' '$1=="decl"{n++} $1=="axiom" || $1=="independent" || $1=="uses"{print}
    END{print n, "reachable declarations"}' "$out/reachable.tsv"
}

replay() {
  local checker
  checker=$(command -v con-leche)
  echo "ffc7a69740a5c2c53a9a580221adf0b5cb3ce405679e312a356e42f16492a621  $checker" | sha256sum -c -
  lake env bash -c 'exec "$1" --verified --jobs="${CHECK_JOBS:-2}" --progress=20% \
    --olean --search-path="$LEAN_PATH" "${@:2}" Jyoya' _ "$checker" \
    "${names[@]/#/--constant=}" 2>&1 | tee "$out/replay.log"
  grep -Fq "emitting records from ${#names[@]} constants" "$out/replay.log"
  grep -Eq 'accepted [1-9][0-9]* declarations \(--verified\)' "$out/replay.log"
}

case "${1:-all}" in
  all|--replay) lake build; axioms; graph; replay ;;
  local) lake build; axioms; graph ;;
  axioms) axioms ;;
  graph) graph ;;
  replay) replay ;;
  *) echo "Usage: bash audit.sh [local|all|axioms|graph|replay]" >&2; exit 2 ;;
esac
