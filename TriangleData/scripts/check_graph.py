"""Check coverage and require the intended derivations in the compiled proof graph."""
from collections import defaultdict, deque
from pathlib import Path
import sys

out = Path(sys.argv[1])
decls, seen_modules, used, roots, geometry = set(), set(), set(), set(), set()
body = defaultdict(list)
dependencies = defaultdict(set)
origin = {}
summary = None
with (out / "dependencies.tsv").open() as lines:
    for row in lines:
        fields = row.rstrip("\n").split("\t")
        if fields[0] == "decl":
            _, module, name = fields
            decls.add(name)
            origin[name] = module
            if module.startswith("Mathlib.Geometry.Euclidean."):
                geometry.add(name)
        elif fields[0] == "import":
            seen_modules.add(fields[1])
        elif fields[0] == "edge":
            _, kind, src, dest = fields
            used.update((src, dest))
            dependencies[src].add(dest)
            if kind == "body" and "TriangleData." in src:
                body[src].append(dest)
        elif fields[0] == "root":
            roots.add(fields[1])
        elif fields[0] == "summary":
            summary = fields[1]
if not summary or "forbidden=0" not in summary or used - decls:
    raise ValueError("Incomplete or failed dependency traversal")
if roots != set((out / "roots.txt").read_text().split()):
    raise ValueError("Missing or unexpected audit roots")
modules = {".".join(p.with_suffix("").parts) for p in Path("TriangleData").rglob("*.lean")}
if modules | {"TriangleData"} != {m for m in seen_modules if m.split(".")[0] == "TriangleData"}:
    raise ValueError("The imported project and on-disk module inventories differ")
if geometry != {"EuclideanGeometry.angle", "InnerProductGeometry.angle"}:
    raise ValueError(f"Unexpected Euclidean geometry dependencies: {geometry}")
print(summary)
print("Reachable Euclidean geometry declarations:", *sorted(geometry))
print("Required proof-body paths:")


def require(start, end):
    queue = deque([["TriangleData." + start]])
    visited = set()
    while queue:
        path = queue.popleft()
        node = path[-1]
        if node in visited:
            continue
        visited.add(node)
        if node == end:
            print(" -> ".join(path))
            return
        for dep in body.get(node, []):
            queue.append([*path, dep])
    raise ValueError(f"No proof-body path from {start} to {end}")


for target in ("canonical_realizes", "second_of_realizes", "polarization", "angle_inner",
               "recover_angle", "quad_factor", "second_iff_sine", "first_iff_second",
               "nondegenerate_iff", "congruent_of_sides", "eq_of_three_distances"):
    require("full", "TriangleData." + target)
for target in ("unique_class_iff", "realizable_iff_valid_second", "second_iff_quad"):
    require("quad_iff_unique_class", "TriangleData." + target)
require("angle_inner", "abs_real_inner_div_norm_mul_norm_le_one")
require("angle_inner", "Real.cos_arccos")

# The new direction must be reached from each result that advertises it.
core = "TriangleData.second_of_sine_quad_weak"
for entry in ("full", "sum_iff_weak", "strict_of_sine_quad_weak", "sine_quad_weak_iff_unique_class"):
    require(entry, core)

# Also follow type and structural edges.  The direct algebraic proof may
# depend on definitions in Basic, but not on the angle sum or prior results.
closure = set()
todo = [core]
while todo:
    node = todo.pop()
    if node in closure:
        continue
    closure.add(node)
    module = origin[node]
    if (node == "TriangleData.Data.Sum" or module.startswith("Mathlib.Geometry.Euclidean.")
            or (module in modules and module not in {"TriangleData.Basic", "TriangleData.WeakTriangle"})
            or module == "TriangleData"):
        raise ValueError(f"Unexpected dependency of {core}: {node} from {module}")
    todo.extend(dependencies[node] - closure)
print(f"Direct weak-triangle proof: {len(closure)} declarations, no angle-sum predicate, "
      "previous triangle results or Euclidean geometry dependencies")

# Exact algorithm proofs must follow the actual arithmetic and determinant paths.
for start, end in (
    ("Exact.checkInt_unique_class", "Exact.checkInt_realizable"),
    ("Exact.checkInt_unique_class", "unique_class_iff"),
    ("Exact.checkInt_realizable", "Exact.checkInt_eq_check"),
    ("Exact.checkInt_realizable", "Exact.check_realizable"),
    ("Exact.check_realizable", "realizable_iff_valid_second"),
    ("Exact.realization_iff_square", "Exact.det_sq"),
    ("Exact.realization_iff_square", "Exact.canonical_coordinates"),
    ("Exact.rationalCoords_realizes", "Exact.rationalCoords_spec"),
    ("Exact.rationalCoords_realizes", "recover_angle"),
    ("Exact.rationalCoords_complete", "Exact.rationalCheck_iff"),
    ("Exact.normalized_radius_sq", "Exact.det_sq"),
    ("Exact.normalized_radius_sq", "Exact.radius_identity"),
    ("Exact.center_exists_unique", "Exact.center_unique"),
):
    require(start, "TriangleData." + end)

# Traversing every type and body of these purely algebraic endpoints must not
# use any pre-existing triangle theorem or Euclidean-angle declaration.
for name in ("Exact.realization_iff_square", "Exact.checkInt_eq_check",
             "Exact.rationalCoords_spec", "Exact.normalized_radius_sq"):
    closure = set()
    todo = ["TriangleData." + name]
    while todo:
        node = todo.pop()
        if node in closure:
            continue
        closure.add(node)
        module = origin[node]
        if (module.startswith("Mathlib.Geometry.Euclidean.")
                or (module.startswith("TriangleData") and module != "TriangleData.Exact")):
            raise ValueError(f"Unexpected dependency of {name}: {node} from {module}")
        todo.extend(dependencies[node] - closure)
    print(f"{name}: {len(closure)} declarations, purely algebraic closure")
