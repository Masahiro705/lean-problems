# Searching for finite certificates

[Project](../README.md) · [Lean checker](../Gamma796/Checker.lean) · [Verification record](../VERIFICATION.md)

A good candidate improves the lower bound on $\Gamma$. Proving that it is optimal at a given cutoff would also require an upper bound on every competing family. The search makes no such claim.

## Saved witnesses

| Cutoff | Parent sets | Exact score of the canonical extension | Verification |
|---|---:|---:|---|
| [25](J025.json) | 5 | $283/700$ | [Lean](../Gamma796/Witness25.lean) and Python |
| [35](J035.json) | 6 | $2599/5600$ | Python |
| [55](J055.json) | 8 | $2792641/5405400$ | [Generated Lean witness](https://github.com/Masahiro705/lean-problems/actions/runs/52576959661) and Python |
| [149](J149.json) | 14 | $146258220493877/231282018717750$ | Python |
| [150](J150.json) | 15 | $4043305624291/6378352013250$ | [Lean](../Gamma796/Witness150.lean) and Python |

The 150-index score is the starting point for the [additional prime-square improvement](../Gamma796/Bounds.lean).

## Check or repeat the search

Run these commands from this directory with Python 3.10 or later. Only the standard library is needed.

```sh
python3 -m unittest -v
python3 search.py check J*.json --expanded
python3 search.py search --cutoff 55 > candidate55.json
python3 search.py search --cutoff 150 --seed 810 > candidate150.json
python3 search.py check candidate55.json candidate150.json --expanded
```

Each JSON row `[r, B]` identifies a parent set. From the previous endpoint plus one through $r$, take $U_j=B\cap[1,j]$. The first interval begins at 1 and $U_0$ is empty. Use one row per index to encode an arbitrary finite family. Each parent is a sorted list of distinct integers in $[1,r]$.

The checker counts ordered products including self-pairs. For distinct cutoffs the Lean proof reuses the reverse orientation by swapping coordinates. Equal cutoffs and the diagonal are always checked. Passing the test for all parents suffices because restricting sets cannot increase product multiplicities. A failed parent test may reject an otherwise valid restricted family. Splitting into one row per index eliminates that source of rejection. With `--expanded`, the checker also tests all actual fibre pairs.

For $e_j=|U_j|-1-\pi(j)$, the script computes both sides of

$$
\sum_{j=1}^{J}\frac{e_j}{j(j+1)}+\frac{e_J}{J+1}
=\sum_{j=1}^{J}\frac{e_j-e_{j-1}}{j}.
$$

Here $e_0=0$ is a convention only for the difference formula. The core Lean definition has $e_0=-1$. The first formula includes every term beyond $J$.

## Generate and check a Lean file

From the parent directory `Erdos796/`, after fetching the Mathlib cache, run

```sh
lake build Gamma796.Fast
tempdir="$(mktemp -d "$PWD/GeneratedXXXXXX")"
python3 search/emit_lean.py search/J055.json > "$tempdir/Candidate.lean"
lake env lean --trust=0 "$tempdir/Candidate.lean"
rm "$tempdir/Candidate.lean"
rmdir "$tempdir"
```

The [generator](emit_lean.py) checks the input and emits the parent lists, one kernel computation per row, the rational score and a theorem bounding the original $\Gamma$. The committed [150-index witness](../Gamma796/Witness150.lean) can be reproduced byte for byte.

```sh
python3 search/emit_lean.py search/J150.json | diff -u Gamma796/Witness150.lean -
```

## How the search works

1. Encode forbidden subsets as hyperedges. Three representations of the same cross product force three distinct factors in the proposed parent. Two different unordered factorizations in a self-product already give at least three ordered representations, forbidding three or four elements together.
2. For small cutoffs, branch on deleting an element from a violated hyperedge. A collection of disjoint violated edges gives a lower bound on the required deletions. The function `small()` records branch choices and target sizes.
3. For larger cutoffs, try insertions, exchanges and partial restarts. Compare candidates by weighted gain and cardinality. At each index choose a largest restriction among compatible parents. The later witnesses replace some earlier parents because an early choice can prevent a better extension.

Changing the seed or iteration count may find a different family. The saved JSON remains directly checkable across Python versions.
