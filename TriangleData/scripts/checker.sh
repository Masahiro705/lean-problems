#!/usr/bin/env bash
# Fetch the independent checker for Linux x86-64, verifying it before execution.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .lake/checker
cd .lake/checker
expected=ffc7a69740a5c2c53a9a580221adf0b5cb3ce405679e312a356e42f16492a621
version=4.38.0-rc2
base="https://github.com/leanprover/lean4/releases/download/v$version"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
curl --retry 3 -fsSL "$base/lean-$version-linux.tar.zst" -o "$tmp/lean.tar.zst"
tar --zstd -xOf "$tmp/lean.tar.zst" "lean-$version-linux/bin/con-leche" > "$tmp/con-leche"
echo "$expected  $tmp/con-leche" | sha256sum -c -
install -m 755 "$tmp/con-leche" con-leche
