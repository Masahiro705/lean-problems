"""Check the locked packages, explicitly named theorems and proof sources."""
import json
from pathlib import Path
import re
import subprocess
import sys

from check_axioms import audit_names

files = [*sorted(Path("TriangleData").rglob("*.lean")), Path("TriangleData.lean")]
expected = audit_names(Path("Audit.lean").read_text())
declared = []
for path in files:
    s = path.read_text()
    if re.search(r"\b(sorry|admit|axiom|opaque|native_decide|unsafe|extern|implemented_by|"
                 r"run_tac|run_cmd|ofReduceBool|ofReduceNat|sorryAx|trustCompiler)\b", s):
        raise ValueError(f"Unexpected declaration or escape in {path}")
    namespace = "TriangleData.Exact" if path.name in {"Exact.lean", "ExactBridge.lean", "ExactExamples.lean"} else "TriangleData"
    if re.findall(r"^namespace\s+(\S+)", s, re.M) != [namespace]:
        raise ValueError(f"Check coverage for the namespace in {path}")
    declared.extend(namespace + "." + t for t in re.findall(
        r"^\s*(?:public +)?(?:theorem|lemma) +([\w.']+)", s, re.M))
if sorted(declared) != sorted(expected):
    raise ValueError(f"Coverage mismatch: {set(declared) ^ set(expected)}")
if not {"TriangleData.full", "TriangleData.quad_iff_unique_class",
        "TriangleData.unique_isometry", "TriangleData.sum_iff_weak",
        "TriangleData.sine_quad_weak_iff_unique_class", "TriangleData.strict_of_sine_quad_weak",
        "TriangleData.second_of_sine_quad_weak",
        "TriangleData.Exact.checkInt_unique_class",
        "TriangleData.Exact.rationalCoords_realizes",
        "TriangleData.Exact.realization_iff_square",
        "TriangleData.Exact.normalized_radius_sq"} <= set(expected):
    raise ValueError("Main theorem missing")

lock = json.loads(Path("lake-manifest.json").read_text())
packages = {pkg["name"]: pkg["rev"] for pkg in lock["packages"]}
if packages["mathlib"] != "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf":
    raise ValueError("Review the dependency audit before changing Mathlib")
for name, rev in packages.items():
    path = Path(lock["packagesDir"]) / name
    git = ["git", "-C", str(path)]
    sha = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
    if sha != rev:
        raise ValueError(f"{name}: expected {rev}, got {sha}")
    subprocess.run([*git, "diff", "--exit-code", "--quiet", "HEAD", "--"], check=True)
    print(name, sha)
Path(sys.argv[1]).write_text("".join(n + "\n" for n in expected))
print(f"{len(files)} proof modules, {len(expected)} public theorems, {len(packages)} pins checked")
