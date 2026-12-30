#!/usr/bin/env bash
# Run in the pinned project. No dependencies beyond Lean, Lake, Mathlib and a POSIX userland.
set -euo pipefail
cd "$(dirname "$0")"
log=$(mktemp)
trap 'rm -f "$log"' EXIT

check_axioms() {
  local n cmd flag name
  # Check both the Mathlib statement and its explicit positive-integer formulation.
  lake env lean -Dmeta.restrict=true Audit.lean | tee "$log"
  n=0
  while read -r cmd flag name; do
    if [[ $cmd == '#print' && $flag == axioms ]]; then
      grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$log" ||
        { echo "Unexpected axiom report for $name" >&2; exit 1; }
      n=$((n + 1))
    fi
  done < Audit.lean
  [[ $n -eq 9 ]] || { echo "Incomplete audit" >&2; exit 1; }
  echo "Checked $n axiom reports."
}

check_dependencies() {
  # This program is outside the proof and runs after all proof files have built.
  lake env lean --run scripts/Reachability.lean > "$log" ||
    { cat "$log" >&2; exit 1; }
  # Check the converse as well. An orphan source never appears in the import graph.
  export LC_ALL=C
  diff -u \
    <({ echo FLT; find FLT -type f -name '*.lean' ! -path 'FLT/Optimality.lean' |
       sed 's/\.lean$//;s|/|.|g'; } | sort) \
    <(awk -F '\t' 'NF == 2 {print $1}' "$log" | sort)
  tail -n 1 "$log"
}

replay() {
  lake env sh -c 'exec con-leche --verified --progress=20% --olean --search-path="$LEAN_PATH" \
    --constant=fermatLastTheorem \
    --constant=OAI.NumberTheory.Beal.Cyclic.Fiber.optimal_bits FLT FLT.Optimality'
}

# CI can report each check separately after building once in the same job.
case "$*" in
  ''|--replay)
    lake build
    check_axioms
    check_dependencies
    if [[ ${1:-} == --replay ]]; then replay; fi
    ;;
  "--only axioms") check_axioms ;;
  "--only dependencies") check_dependencies ;;
  "--only replay") replay ;;
  *) echo "Usage: bash audit.sh [--replay | --only {axioms|dependencies|replay}]" >&2; exit 2 ;;
esac
