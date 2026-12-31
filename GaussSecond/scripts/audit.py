"""Fail closed on an incomplete proof audit, new imports or unreviewed character lemmas."""
import os
import re
import sys
from pathlib import Path

root = Path("GaussSecond")
general = os.environ.get("GAUSS_ROUTE", "descent") == "classical"
audit = Path("AuditClassical.lean" if general else "Audit.lean")
entry = root / "Classical.lean" if general else Path("GaussSecond.lean")
shared = [root / (t + ".lean") for t in ("Character", "Counting", "Lift", "Reduction")]
sources = (sorted((root / "Classical").rglob("*.lean")) if general else
           sorted(f for f in root.glob("*.lean") if f != root / "Classical.lean"))
modules = {".".join(f.with_suffix("").parts) for f in sources + (shared if general else [])}
prefix = "GaussSecond.ClassicalProof." if general else "GaussSecond."
local = "GaussSecond."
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


def theorem_names(files):
    result = set()
    for p in files:
        namespaces = []
        for line in p.read_text().splitlines():
            if line.startswith("namespace "):
                namespaces.append(line.split()[1])
            elif line.startswith("end ") and namespaces and line.split()[1] == namespaces[-1]:
                namespaces.pop()
            m = re.match(r"^(?:@\[[^\]]+\] )?(?:theorem|lemma) ([\w.']+)", line)
            if m:
                result.add(".".join(namespaces + [m[1]]))
    return result


def roots():
    names = re.findall(r"^#print axioms (\S+)$", audit.read_text(), re.M)
    declarations = theorem_names(sources)
    for f in [entry, *sources, *(shared if general else [])]:
        src = f.read_text()
        forbidden = re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|"
                              r"run_tac|run_cmd|ofReduceBool|ofReduceNat|sorryAx)\b", src)
        require(not forbidden, f"Forbidden source token in {f}: {forbidden}")
    require(set(names) == declarations and len(names) == len(declarations) and qr in names,
            f"Incorrect root list in Audit.lean: {set(names) ^ declarations}")
    return set(names)


def check_axioms(path, names):
    seen = set()
    for line in path.read_text().splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
        if not m:
            none = re.fullmatch(r"'(.+)' does not depend on any axioms", line)
            require(none and none[1] not in seen, "Unexpected Lean output: " + line)
            seen.add(none[1])
            continue
        name, deps = m.groups()
        require(name not in seen, "Duplicate report: " + name)
        seen.add(name)
        require(set(deps.split(", ")) <= axioms, "Disallowed axioms: " + line)
    require(seen == names, f"Incomplete axiom audit: {seen ^ names}")
    print(f"Checked statements and {len(names)} axiom reports.")


def external_ok(module, name):
    return not bad.search(module) and not bad.search(name)


def verify_paths(path, edges, main):
    """Require proof-body paths through the general results, separately for VIII and XI."""
    from collections import deque

    def walk(start, goal):
        todo = deque([[start]])
        visited = {start}
        while todo:
            chain = todo.popleft()
            if chain[-1] == goal:
                return chain
            for child in sorted(edges.get(chain[-1], set()) - visited):
                visited.add(child)
                todo.append(chain + [child])
        raise SystemExit(f"Missing value dependency from {start} to {goal}")

    def full(n):
        return n if n.startswith("GaussSecond.") else prefix + n

    branches = [
        "signed_reciprocity first_one one_way signed_leading prime_character prime_limit",
        "signed_reciprocity three_forms pair_limit",
    ]
    ends = [
        "ambiguous_count count_by_classes marks_per_class normal_fiber",
        "ambiguous_count normal_count unitary_card",
        "GaussSecond.genus_bound GaussSecond.square_count",
    ]
    paths = []
    for b in branches:
        for e in ends:
            chain = [qr]
            for stage in (b + " projection_limit complete_limit genus_limit " + e).split():
                chain.extend(walk(chain[-1], full(stage))[1:])
            require(set(chain) <= main, "Proof-body path leaves main closure")
            paths.append(" -> ".join(chain))
    path.with_name("proof-paths.txt").write_text("\n".join(paths) + "\n")
    print(f"Verified {len(paths)} proof-body paths via the complete genus bound.")


def check_graph(path, names):
    edges = {}
    imports, seen, main, used, chars, audited = set(), set(), set(), set(), set(), set()
    control = False
    for line in path.read_text().splitlines():
        if line.startswith("edge\t"):
            _, parent, child = line.split("\t")
            edges.setdefault(parent, set()).add(child)
        elif line.startswith("import\t"):
            _, module = line.split("\t")
            imports.add(module)
            if not module.startswith(local):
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
            if not module.startswith(local):
                require(external_ok(module, name), "Forbidden dependency: " + line)
            if module.startswith(basic):
                chars.add(module + "\t" + name)
    require(control, "The indirect negative control was not rejected")
    require(audited == axioms, f"Incorrect axiom union: {audited}")
    require(names <= seen, f"Missing root: {names - seen}")
    require(modules == {m for m in used if m.startswith(local)}, "Orphan proof file")
    imports_local = {m for m in imports if m.startswith(local) or m == "GaussSecond"}
    permitted = modules | {".".join(entry.with_suffix("").parts)}
    require(imports_local == permitted, f"Cross-proof or missing imports: {imports_local ^ permitted}")
    nt = {m for m in imports if m.startswith("Mathlib.NumberTheory.")}
    require(nt == allowed_nt, f"Number theory imports changed: {nt ^ allowed_nt}")
    reviewed = set(Path("scripts/characters.tsv").read_text().splitlines())
    if general:
        # The class-group proof uses the integer API only, never the Nat specialization.
        reviewed.remove(basic + "Basic\tlegendreSym.eq_one_iff'")
    require(chars == reviewed, f"Unreviewed character dependencies: {chars ^ reviewed}")
    stages = {prefix + n for n in """
    quadratic_reciprocity signed_reciprocity first_one one_way genus_one both_three
    mixed_form at_most_two genus_two same_character represented_root eval_product
    odd_order diagonal_pair diagonal_pell split_two negative_pell descent
    norm_power reduction_pigeonhole form_tower neg_one_necessary compose tower_compose principal_action
    """.split()}
    if general:
        verify_paths(path, edges, main)
        stages = {prefix + n for n in """
        quadratic_reciprocity signed_reciprocity three_forms first_one one_way signed_leading
        prime_limit pair_limit projection_limit complete_limit complete_square character_vector_card
        genus_limit ambiguous_count count_by_classes marks_per_class normal_fiber pell_reps
        Form.auto_surj normalize normal_unique two_torsion_iff ambiguous_iff
        normal_count unitary_card cls_mul cls_eq concordant concordant_lat inverse_lat
        Form.Proper.similar Form.proper_of_similar character_value minus_one_congruence
        """.split()} | {"GaussSecond.genus_bound", "GaussSecond.square_count",
                        "GaussSecond.reduction_pigeonhole", "GaussSecond.same_character"}
        excluded = {"GaussSecond." + n for n in """
        quadratic_reciprocity signed_reciprocity genus_one genus_two power_principal
        norm_power descent odd_order both_three mixed_form form_tower small_rep
        """.split()}
        require(not seen.intersection(excluded), f"Descent proof used: {excluded & seen}")
    require(stages <= main, f"Missing proof stages: {stages - main}")
    require(not main.intersection({prefix + n for n in [
        "square_two_iff", "square_neg_two_iff", "two_of_one_seven", "minus_two_of_three",
        "two_necessary", "neg_two_necessary", "two_congruence", "minus_two_congruence",
        "two_positive", "minus_two_positive"]}), "A supplement for 2 entered reciprocity")
    print(f"Inspected {len(imports)} imported modules, {len(nt)} in Mathlib.NumberTheory.")
    print(f"Main: {len(main)} declarations, including {len(main & names)} public proof roots.")
    print(f"Union: {len(seen)} declarations in {len(used)} modules, {len(modules)} project modules.")
    print(f"All {len(chars)} character declarations match the reviewed list.")
    print("Recovered and rejected the control dependency at_neg -> at_neg_one.")
    print("No forbidden reciprocity or supplementary law, missing body or extra axiom.")


if __name__ == "__main__":
    {"axioms": check_axioms, "graph": check_graph}[sys.argv[1]](Path(sys.argv[2]), roots())
