# Verification of the classification and composition laws

Lean 4.37.1, Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.
All nine dependency checkouts matched the lock. The local run started with
an empty project build directory and reused the dependency cache.

| Check | Result |
|---|---|
| Lake build | 3,707 jobs including dependencies |
| Public theorem roots, `lean --trust=0 Audit.lean` | 187 reports, including 51 new theorems and 4 previously unlisted attributed theorems |
| Permitted axioms | 2 roots used none, 18 used only `propext`, 167 used `propext`, `Classical.choice`, `Quot.sound` |
| Transitive dependencies | 3,630 imports, 15,767 reachable declarations, 18 proof-body paths |
| Independent replay | 15,051 declarations accepted by con-leche in verified mode |
| Finite regression | 150,368 maps and 69 classes in aggregate, plus 142,244 composable pairs |

The dependency walk inspects types, opaque values and inductive declarations
in the imported Lean environment. The separate NDJSON export contains the
records emitted by Lean's named-root exporter. These counts measure different
sets. The replay script checks that every requested root has an exported proof
before passing the export to the checker.

The proof-path tests include the routes from `saturated_comp` to
`saturated_formula`, from `Circle.realize_comp` to both composition cases,
from `CircleModel.encode_comp` to transport across the intermediate space,
and from `modelEnd_spec` to the dihedral multiplication and the inverse on
seeds. The source scan also includes declarations with inline attributes.

The Python regression compares actual composite maps with the code law for
all pairs with half-sizes in {2, 3} and for all pairs of saturated maps
from C_8 through C_4 to C_2. The regression is independent of the Lean proofs.

Run `bash audit.sh` after the setup in the [README](README.md). The script
checks the SHA-256 of con-leche from the Lean 4.38.0-rc2 release and puts that
directory first even inside Lake's environment. The [dedicated CI](../.github/workflows/finite-circle.yml)
runs this audit and retains its logs. The results above are local.
