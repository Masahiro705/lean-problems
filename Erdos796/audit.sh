#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# --replay includes the build and axiom reports. CI splits these from replay.
mode=audit
case "${1:-}" in
  --replay) mode=all; shift ;;
  --only-replay) mode=replay; shift ;;
esac
lean --version | grep -F 'version 4.37.1,'
if (( $# == 0 )); then
  python3 scripts/check_sources.py
  set -- Gamma796 Erdos796.FullProof Erdos796.ImprovedProof
fi
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
for target in "$@"; do
  case "$target" in
    Gamma796) audit=Audit.lean ;;
    Erdos796.FullProof) audit=AuditFull.lean ;;
    Erdos796.ImprovedProof) audit=AuditImproved.lean ;;
    *) echo "Unknown target $target" >&2; exit 2 ;;
  esac
  if [[ $mode != replay ]]; then
    lake build "$target"
    if [[ $target == Gamma796 ]]; then
      lake build Gamma796.Tests
      lake env lean --run scripts/CheckEnvelope.lean 9
    fi
    lake env lean --trust=0 "$audit" | tee "$log"
    python3 scripts/check_axioms.py "$audit" "$log"
  fi
  if [[ $mode != audit ]]; then
    lake env python3 scripts/replay.py "$target" "$audit"
  fi
done
