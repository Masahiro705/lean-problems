"""Require all public theorem roots and reject untrusted proof escapes."""
from pathlib import Path
import re
src = sorted(Path("RubikRU").rglob("*.lean")) + [Path("RubikRU.lean")]
names = set()
for path in src:
    ns = []
    s = path.read_text()
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|run_tac|run_cmd|ofReduceBool|ofReduceNat|sorryAx)\b", s), path
    for line in s.splitlines():
        if line.startswith("namespace "):
            ns.append(line.split()[1])
        elif line.startswith("end ") and ns and ns[-1] == line.split()[1]:
            ns.pop()
        mt = re.match(r"^(?:@\[[^\]]+\]\s+)*(?:theorem|lemma) ([\w.']+)", line)
        if mt:
            names.add(".".join(ns + [mt[1]]))

actual = set(re.findall(r"^#print axioms (\S+)$", Path("Audit.lean").read_text(), re.M))
assert names == actual, (names - actual, actual - names)
print(f"{len(names)} public theorem roots and source-policy check passed.")
