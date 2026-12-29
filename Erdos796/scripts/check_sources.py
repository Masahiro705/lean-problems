"""Verify target separation, coverage, and the proof-source policy."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
LIBS = ("Erdos796", "Gamma796", "PrimeNumberTheoremAnd")
EXTERNAL = {"Mathlib", "Batteries", "Lean", "Std", "Init"}
FORBIDDEN = re.compile(
    r"\b(sorry|admit|axiom|unsafe|native_decide|interval_decide|sorryAx|implemented_by|extern)\b"
)


def check(condition, message):
    if not condition:
        raise SystemExit(message)


graph = {}
for path in sorted(ROOT.glob("*.lean")) + [
    p for lib in LIBS for p in sorted((ROOT / lib).rglob("*.lean"))
]:
    name = ".".join(path.relative_to(ROOT).with_suffix("").parts)
    source = path.read_text()
    for line, text in enumerate(source.splitlines(), 1):
        match = FORBIDDEN.search(text)
        check(not match, f"{name} line {line} contains {match and match.group()}")
    graph[name] = {m for m in re.findall(r"^(?:public )?import (\S+)", source, re.M)
                   if m.split(".")[0] not in EXTERNAL}


def closure(root):
    seen = set()
    todo = [root]
    while todo:
        name = todo.pop()
        check(name in graph, f"Unknown local dependency {name}")
        if name not in seen:
            seen.add(name)
            todo.extend(graph[name])
    print(f"{root} imports {len(seen)-1} local modules")
    return seen


gamma = closure("Gamma796")
full = closure("Erdos796.FullProof")
improved = closure("Erdos796.ImprovedProof")
check(all(not m.startswith("PrimeNumberTheoremAnd.") for m in gamma),
      "Gamma796 imports the quantitative PNT")
check("Erdos796.FullProof" not in gamma, "Gamma796 imports the full proof")
check(all(not m.startswith("Gamma796") for m in full), "FullProof uses improved bounds")
check(gamma | full < improved, "ImprovedProof must extend both proofs")
check("Erdos796.CanonicalScore" in gamma & full, "Missing common score identity")
check("PrimeNumberTheoremAnd.MediumPNT" in full, "Missing quantitative PNT")
tests = {"Gamma796.Tests", "Audit", "AuditFull", "AuditImproved"}
missing = graph.keys() - improved - tests
check(not missing, f"Unbuilt modules {sorted(missing)}")
print(f"Checked {len(graph)} Lean files, {len(improved)} in the combined proof")
