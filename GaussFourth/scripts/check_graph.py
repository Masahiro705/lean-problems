"""Check the complete transitive value/type closure for earlier reciprocity proofs."""
import re, sys
from pathlib import Path
lines = Path(sys.argv[1]).read_text().splitlines()
paths, decls, imports = [], [], []
for line in lines:
    tag, *fields = line.split("\t")
    if tag == "historical-path":
        paths.append(fields[0])
    elif tag == "import":
        mod = fields[0]
        if re.search(r"QuadraticReciprocity|Kronecker(Sym|Symbol)|JacobiSymbol|LegendreSymbol.QuadraticChar.GaussSum", mod, re.I):
            raise SystemExit(f"Forbidden earlier reciprocal-law import: {mod}")
        imports.append(mod)
    elif tag == "decl":
        mod, name = fields
        if not mod.startswith("GaussFourth"):
            if re.search(r"reciproc|Kronecker(Sym|Symbol)|JacobiSymbol|GaussLemma|gauss_lemma|quadraticChar_odd_prime|LegendreSymbol.QuadraticChar.GaussSum", mod + " " + name, re.I):
                raise SystemExit(f"Forbidden earlier reciprocal-law dependency: {mod} {name}")
        decls.append((mod, name))
    else:
        raise SystemExit(f"Unexpected closure entry {line}")
assert len(paths) == 7 and len(decls) > 1000
print(f"Checked {len(imports)} imports; {len(decls)} reachable declarations; {len(paths)} historical proof dependencies.")
