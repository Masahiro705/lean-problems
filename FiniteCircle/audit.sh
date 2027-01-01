#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake/finite-circle-audit
python3 scripts/check_sources.py
python3 scripts/regression.py | tee .lake/finite-circle-audit/regression.log
out=.lake/finite-circle-audit
lake --log-level=error build FiniteCircle
lake --log-level=error env lean --trust=0 Audit.lean | tee "$out/axioms.log"
python3 scripts/check_axioms.py Audit.lean "$out/axioms.log"
mapfile -t roots < <(awk '/^#print axioms / {print $3}' Audit.lean)
lake --log-level=error env lean --run scripts/Reachability.lean "${roots[@]}" > "$out/reachable.tsv"
python3 scripts/check_graph.py "$out/reachable.tsv"
checker=$(command -v con-leche)
echo "ffc7a69740a5c2c53a9a580221adf0b5cb3ce405679e312a356e42f16492a621  $checker" | sha256sum -c -
# Prepend the pinned checker after Lake has added leanexport to PATH.
lake --log-level=error env bash -c '
  export PATH="$1:$PATH"
  exec python3 scripts/replay.py FiniteCircle Audit.lean
' replay "$(dirname "$checker")" 2>&1 | tee "$out/replay.log"
