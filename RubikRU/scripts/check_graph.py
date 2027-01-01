"""Validate the transitive dependency audit and actual proof-body routes."""
import sys
from pathlib import Path
decls = []
imports = []
paths = []
independent = []
for line in Path(sys.argv[1]).read_text().splitlines():
    tag, *fields = line.split("\t")
    if tag == "import":
        imports.append(fields[0])
    elif tag == "decl":
        decls.append(tuple(fields))
    elif tag == "proof-path":
        paths.append(fields[0])
    elif tag == "independent":
        independent.append(fields[0])
    else:
        raise SystemExit(f"Unexpected entry: {line}")
assert len(paths) == 13 and len(decls) > 1000
assert set(independent) == {"RubikRU.structural_generated_eq_top", "RubikRU.full_group_card"}
assert all("sorryAx" not in name and "ofReduceBool" not in name and "ofReduceNat" not in name for _, name in decls)
assert all(mod.startswith(("Init", "Lean", "Std", "Mathlib", "RubikRU", "Batteries", "Aesop", "Qq", "ProofWidgets", "Plausible", "LeanSearchClient", "ImportGraph", "Cli")) for mod, _ in decls)
print(f"Checked {len(imports)} imports, {len(decls)} reachable declarations, {len(paths)} proof-body paths, {len(independent)} distance-independent structural roots.")
