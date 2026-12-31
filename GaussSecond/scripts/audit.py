"""Fail closed on an incomplete proof audit, new imports or unreviewed character lemmas."""
import re
import sys
from pathlib import Path

root = Path("GaussSecond")
sources = sorted(root.rglob("*.lean"))
modules = {".".join(f.with_suffix("").parts) for f in sources}
prefix = "GaussSecond."
qr = prefix + "quadratic_reciprocity"
basic = "Mathlib.NumberTheory.LegendreSymbol."
allowed_nt = {"Mathlib.NumberTheory." + m for m in """
Divisors Padics.PadicVal.Defs MulChar.Basic LegendreSymbol.ZModChar
LegendreSymbol.QuadraticChar.Basic LegendreSymbol.Basic Real.Irrational
DiophantineApproximation.Basic Zsqrtd.Basic Pell
""".split()}
bad = re.compile(r"reciproc|gauss_?sum|gauss_?lemma|gausseisenstein|jacobi_?symbol|"
                 r"at_neg_one|at_neg_two|at_two|isSquare_neg_one|exists_sq_eq_(neg_)?(one|two)_iff|"
                 r"mod_four_ne_three_of_sq|quadraticChar_neg_one$|sorryAx|native_decide|"
                 r"ofReduce(Bool|Nat)", re.I)
axioms = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def roots():
    names = re.findall(r"^#print axioms (\S+)$", Path("Audit.lean").read_text(), re.M)
    declarations = set()
    for f in [Path("GaussSecond.lean"), *sources]:
        src = f.read_text()
        forbidden = re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|"
                              r"run_tac|run_cmd|ofReduceBool|ofReduceNat|sorryAx)\b", src)
        require(not forbidden, f"Forbidden source token in {f}: {forbidden}")
        declarations.update(prefix + n for n in re.findall(
            r"^(?:theorem|lemma) ([a-z0-9_']+)\b", src, re.M))
    require(set(names) == declarations and len(names) == len(declarations) and qr in names,
            f"Incorrect root list in Audit.lean: {set(names) ^ declarations}")
    return set(names)


def check_axioms(path, names):
    seen = set()
    for line in path.read_text().splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
        require(m, "Unexpected Lean output: " + line)
        name, deps = m.groups()
        require(name not in seen, "Duplicate report: " + name)
        seen.add(name)
        require(set(deps.split(", ")) <= axioms, "Disallowed axioms: " + line)
    require(seen == names, f"Incomplete axiom audit: {seen ^ names}")
    print(f"Checked statements and {len(names)} axiom reports.")


def external_ok(module, name):
    return not bad.search(module) and not bad.search(name)


def check_graph(path, names):
    imports, seen, main, used, chars, audited = set(), set(), set(), set(), set(), set()
    control = False
    for line in path.read_text().splitlines():
        if line.startswith("import\t"):
            _, module = line.split("\t")
            imports.add(module)
            if not module.startswith(prefix):
                require(external_ok(module, ""), "Forbidden import: " + module)
        elif line.startswith("axiom\t"):
            audited.add(line.split("\t")[1])
        elif line == "control\tlegendreSym.at_neg\tlegendreSym.at_neg_one":
            control = not external_ok(basic + "Basic", "legendreSym.at_neg_one")
        else:
            tag, module, name = line.split("\t")
            require(tag in ("main", "other") and module in imports and name not in seen,
                    "Unknown or duplicate declaration: " + line)
            seen.add(name)
            used.add(module)
            if tag == "main":
                main.add(name)
            if not module.startswith(prefix):
                require(external_ok(module, name), "Forbidden dependency: " + line)
            if module.startswith(basic):
                chars.add(module + "\t" + name)
    require(control, "The indirect negative control was not rejected")
    require(audited == axioms, f"Incorrect axiom union: {audited}")
    require(names <= seen, f"Missing root: {names - seen}")
    require(modules == {m for m in used if m.startswith(prefix)}, "Orphan proof file")
    nt = {m for m in imports if m.startswith("Mathlib.NumberTheory.")}
    require(nt == allowed_nt, f"Number theory imports changed: {nt ^ allowed_nt}")
    reviewed = set(Path("scripts/characters.tsv").read_text().splitlines())
    require(chars == reviewed, f"Unreviewed character dependencies: {chars ^ reviewed}")
    stages = {prefix + n for n in """
    quadratic_reciprocity signed_reciprocity first_one one_way genus_one both_three
    mixed_form at_most_two genus_two same_character represented_root eval_product
    odd_order diagonal_pair diagonal_pell split_two negative_pell descent
    norm_power reduction_pigeonhole form_tower neg_one_necessary compose tower_compose principal_action
    """.split()}
    require(stages <= main, f"Missing proof stages: {stages - main}")
    require(not main.intersection({prefix + n for n in [
        "square_two_iff", "square_neg_two_iff", "two_of_one_seven", "minus_two_of_three",
        "two_necessary", "neg_two_necessary"]}), "A supplement for 2 entered reciprocity")
    print(f"Inspected {len(imports)} imported modules, {len(nt)} in Mathlib.NumberTheory.")
    print(f"Main: {len(main)} declarations, including {len(main & names)} public proof roots.")
    print(f"Union: {len(seen)} declarations in {len(used)} modules, {len(modules)} project modules.")
    print(f"All {len(chars)} character declarations match the reviewed list.")
    print("Recovered and rejected the control dependency at_neg -> at_neg_one.")
    print("No forbidden reciprocity or supplementary law, missing body or extra axiom.")


if __name__ == "__main__":
    {"axioms": check_axioms, "graph": check_graph}[sys.argv[1]](Path(sys.argv[2]), roots())
