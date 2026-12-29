#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build Gamma796
lake env lean --trust=0 Audit.lean
