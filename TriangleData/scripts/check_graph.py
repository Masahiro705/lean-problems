"""Check coverage and require the intended derivations in the compiled proof graph."""
from collections import defaultdict, deque
from pathlib import Path
import sys

out = Path(sys.argv[1])
decls, seen_modules, used, roots, geometry = set(), set(), set(), set(), set()
body = defaultdict(list)
summary = None
with (out / "dependencies.tsv").open() as lines:
    for row in lines:
        fields = row.rstrip("\n").split("\t")
        if fields[0] == "decl":
            _, module, name = fields
            decls.add(name)
            if module.startswith("Mathlib.Geometry.Euclidean."):
                geometry.add(name)
        elif fields[0] == "import":
            seen_modules.add(fields[1])
        elif fields[0] == "edge":
            _, kind, src, dest = fields
            used.update((src, dest))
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
