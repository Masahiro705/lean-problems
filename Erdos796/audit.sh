#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.37.1,'
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|interval_decide|sorryAx|implemented_by|extern)([^[:alnum:]_]|$)' \
    Erdos796/*.lean Gamma796/*.lean Gamma796.lean Audit.lean; then
  echo 'Forbidden token in the Lean sources' >&2
  exit 1
fi
lake build Gamma796 Gamma796.Tests
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake env lean --trust=0 Audit.lean | tee "$log"
python3 - "$log" <<'PY'
from pathlib import Path
import re, sys
expected = re.findall(r"^#print axioms (\S+)", Path("Audit.lean").read_text(), re.M)
reports = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", Path(sys.argv[1]).read_text()))
if not expected or set(expected) != set(reports):
    sys.exit("Incomplete or unexpected audit output")
for name, axioms in reports.items():
    if not set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}:
        sys.exit(f"Unexpected assumptions in {name} {axioms}")
print(f"Checked {len(expected)} axiom reports")
PY
