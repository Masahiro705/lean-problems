"""Check each named Lean report, including the no-axioms case."""
from pathlib import Path
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def audit_names(source):
    expected = re.findall(r"^#print axioms (\S+)", source, re.M)
    if not expected or len(expected) != len(set(expected)):
        raise ValueError("Empty or duplicate audit requests")
    return expected


def check(source, log):
    expected = audit_names(source)
    reports = re.findall(
        r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log
    )
    if sorted(name for name, _ in reports) != sorted(expected):
        raise ValueError("Missing, duplicate or unexpected Lean output")
    for name, values in reports:
        extra = {item.strip() for item in values.split(",") if item.strip()} - ALLOWED
        if extra:
            raise ValueError(f"Unexpected assumptions in {name} {sorted(extra)}")
    return len(expected)


if __name__ == "__main__":
    source, log = (Path(p).read_text() for p in sys.argv[1:])
    print(f"Checked {check(source, log)} axiom reports in {sys.argv[1]}")
