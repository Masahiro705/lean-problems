"""Enforce exact root names and axiom sets. Lean can wrap long reports."""
from pathlib import Path
import re
import sys

NORMAL = {"propext", "Classical.choice", "Quot.sound"}
NATIVE = "Sigma4.checked._native.native_decide.ax_1_1"

def audit(final, log):
    expected = (["checked", "not_injective", "sigma_four_not_injective"] if final else
                ["moment2", "quadratic_weight_bound", "cost_of_flips",
                 "Forest.forest_collision", "Witness.sound", "Packed.noninj_of_check"])
    records = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
    if [n for n, _ in records] != ["Sigma4." + n for n in expected]:
        raise SystemExit("Unexpected or missing axiom reports")
    for name, body in records:
        got = {a.strip() for a in body.split(",")}
        want = NORMAL | {NATIVE} if final else NORMAL
        if name == "Sigma4.checked":
            want = {"propext", NATIVE}
        if got != want:
            raise SystemExit(f"{name} has {got}, expected {want}")
    print(f"Checked {len(records)} exact axiom sets")


if __name__ == "__main__":
    stage, path = sys.argv[1:]
    if stage not in ("theory", "final"):
        raise SystemExit("Expected theory or final")
    audit(stage == "final", Path(path).read_text())
