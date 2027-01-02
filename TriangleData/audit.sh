#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
out=.lake/audit
mkdir -p "$out"
# Lake adds the toolchain's own bin directory. Keep the selected checker absolute.
if [[ -z "${CON_LECHE:-}" ]]; then
  if [[ -x .lake/checker/con-leche ]]; then
    CON_LECHE="$PWD/.lake/checker/con-leche"
  else
    CON_LECHE="$(command -v con-leche)"
  fi
fi
export CON_LECHE
lean --version
lake build TriangleData 2>&1 | tee "$out/build.log"
python3 scripts/check_sources.py "$out/roots.txt" | tee "$out/sources.log"
lake env lean --trust=0 -DwarningAsError=true Audit.lean | tee "$out/axioms.log"
python3 scripts/check_axioms.py Audit.lean "$out/axioms.log"
lake env lean --run DependencyAudit.lean TriangleData "$out/roots.txt" > "$out/dependencies.tsv"
python3 scripts/check_graph.py "$out" | tee "$out/paths.log"
lake env python3 scripts/replay.py TriangleData Audit.lean 2>&1 | tee "$out/replay.log"
python3 scripts/check_exact.py | tee "$out/exact-controls.log"
lake env lean --run scripts/BenchExact.lean | tee "$out/exact-benchmark.log"
