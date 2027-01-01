#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake/gauss-fourth-audit
python3 scripts/check_sources.py
out=.lake/gauss-fourth-audit
lake build GaussFourth
lake env lean --trust=0 Audit.lean | tee "$out/axioms.log"
python3 scripts/check_axioms.py Audit.lean "$out/axioms.log"
mapfile -t roots < <(awk '/^#print axioms / {print $3}' Audit.lean)
lake env lean --run scripts/Reachability.lean "${roots[@]}" > "$out/reachable.tsv"
python3 scripts/check_graph.py "$out/reachable.tsv"
lake env python3 scripts/replay.py GaussFourth Audit.lean 2>&1 | tee "$out/replay.log"
