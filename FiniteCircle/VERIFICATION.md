# Verification

Local locked build on Lean 4.37.1, Mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf:

- 6,715 build jobs (including dependencies).
- 132 named mathematical theorem roots checked with `#print axioms` at trust level 0. Only Lean's standard `propext`, `Classical.choice`, `Quot.sound` are permitted.
- Full transitive value-and-type closure: 5,152 imported modules, 15,254 reachable declarations, 8 checked proof-body paths.
- Same-toolchain named-root NDJSON export; **14,558 declarations accepted in verified mode by independently pinned con-leche (Lean 4.38.0-rc2 release binary)**.
- Independent Python enumeration of 150,368 monotone maps (2≤m≤6, 2≤n≤4), 69 homotopy classes in aggregate, checked against the general formula and saturated singleton property.

The finite regression is not a proof of the general formula and is not a dependency of any Lean theorem. `scripts/check_sources.py` requires every publicly written theorem root to be in the audit and rejects untrusted proof escapes. `scripts/Reachability.lean` follows both types and proof bodies, including opaque values and the required inductive declarations; it checks the actual paths from the topological statement to the combinatorial classification, from the count to code injection/surjection, and from the generalizations to the corresponding core-transfer arguments.

The [dedicated CI](../.github/workflows/finite-circle.yml) reproduces the checks from a new checkout with locked dependencies, a checked SHA-256 for the independent checker, and retained logs. The CI badge is the authoritative remote status.
