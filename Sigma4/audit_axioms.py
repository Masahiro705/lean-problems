"""Enforce exact root names and axiom sets. Lean can wrap long reports."""
from pathlib import Path
import re
import sys

NORMAL = {"propext", "Classical.choice", "Quot.sound"}
NATIVE = "Sigma4.checked._native.native_decide.ax_1_1"

ROOTS = {
    "theory": ["Short.integer_amgm", "Short.weighted_collision", "Short.coordinate_collision",
               "repeated_moment", "Forest.forest_collision", "Witness.weight_bound",
               "Witness.select", "PrimeTable.bases", "Witness.sound", "Packed.noninj_of_check"],
    "concrete": ["sigma_four_of_check"],
    "final": ["checked", "not_injective", "sigma_four_not_injective"],
}


def audit(stage, log):
    expected = ROOTS[stage]
    records = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
    if [n for n, _ in records] != ["Sigma4." + n for n in expected]:
        raise SystemExit("Unexpected or missing axiom reports")
    for name, body in records:
        got = {a.strip() for a in body.split(",")}
        want = NORMAL | {NATIVE} if stage == "final" else NORMAL
        if name == "Sigma4.checked":
            want = {"propext", NATIVE}
        if name == "Sigma4.Witness.weight_bound":
            want = NORMAL - {"Classical.choice"}
        if got != want:
            raise SystemExit(f"{name} has {got}, expected {want}")
    print(f"Checked {len(records)} exact axiom sets")


if __name__ == "__main__":
    stage, path = sys.argv[1:]
    audit(stage, Path(path).read_text())
