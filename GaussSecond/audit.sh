#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export GAUSS_ROUTE=descent
module=GaussSecond
audit=Audit.lean
out=.lake/gauss-audit
if [[ ${1:-} == --classical ]]; then
  export GAUSS_ROUTE=classical
  module=GaussSecond.Classical
  audit=AuditClassical.lean
  out=.lake/gauss-classical-audit
  shift
fi
mkdir -p "$out"
mapfile -t names < <(awk '/^#print axioms / {print $3}' "$audit")
[[ ${#names[@]} -gt 0 ]]

axioms() {
  lake env lean --trust=0 -DautoImplicit=false "$audit" | tee "$out/axioms.log"
  python3 scripts/audit.py axioms "$out/axioms.log"
}

graph() {
  lake env lean --run scripts/Reachability.lean "${names[@]}" > "$out/reachable.tsv" ||
    { tail -25 "$out/reachable.tsv" >&2; exit 1; }
  python3 scripts/audit.py graph "$out/reachable.tsv"
}

replay() {
  local checker
  checker=$(command -v con-leche)
  echo "ffc7a69740a5c2c53a9a580221adf0b5cb3ce405679e312a356e42f16492a621  $checker" | sha256sum -c -
  lake env bash -c 'exec "$1" --verified --jobs="${CHECK_JOBS:-2}" --progress=20% \
    --olean --search-path="$LEAN_PATH" "${@:3}" "$2"' _ "$checker" "$module" \
    "${names[@]/#/--constant=}" 2>&1 | tee "$out/replay.log"
  grep -Eq 'accepted [0-9]+ declarations \(--verified\)' "$out/replay.log"
}

case "${1:-all}" in
  all|--replay) lake build "+$module"; axioms; graph; replay ;;
  axioms) axioms ;;
  graph) graph ;;
  replay) replay ;;
  *) echo "Usage: bash audit.sh [--classical] [all|axioms|graph|replay]" >&2; exit 2 ;;
esac
