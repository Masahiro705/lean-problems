# Verification and measured computation

## Local verification, 2027-01-02 JST

- Lean v4.37.1. Mathlib pinned `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`; exact package lock committed. Full build: 6,739 jobs including 27 local modules and umbrella root.
- Source policy: every public theorem is listed in `Audit.lean` (147). All named reports checked with Lean trust level 0. Main group isomorphism, exact order, physical diameter proofs, alternative structural generation, 3×3×3 parity characterization and order use only the three standard Lean/Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`); packed-table checks do not introduce a trusted native computation axiom. No added axiom or unproved declaration.
- Type-and-proof-body closure: 5,164 imports, 13,862 reachable kernel declarations, 13 required proof-body paths, plus a negative dependency check that the two structural generation/order roots do not reach the 29,160-state metric certificates.
- Independent Lean 4.38.0-rc2 con-leche replay of all 147 named roots: **13,276 declarations accepted** (`--verified`), 15.8 s including parsing, 15.7 s checking, peak RSS 1.79 GiB.
- Independent integer Python checks: generate packed position, twist and distance tables, then separately perform a sticker-permutation BFS on 18 stickers. Both QTM and FTM distances agree for every one of the 29,160 states. Distinct exact histogram endpoints: QTM 17 (18 states), FTM 14 (22). Six adjacent edge transposition words verified; the pure edge-cycle construction independently computed. No enumeration of the 73,483,200 full-cube states.
- The proof of the shortest path theorem uses only local label conditions checked over all states and moves, not the correctness of either BFS implementation. The 120 positional word certificates, twist generation, geometric sticker/edge bridges, exact half/inverse move semantics, and explicit edge-only 3-cycle are separately checked.

## Same-output paired Lean benchmark

Compare the direct 18-sticker permutation BFS (packed permutation, hash-map visited set) against the factored position × twist BFS (two small precomputed transitions and a dense visited array). Both compute the **entire** distance distribution, not just the diameter. Every timed pair is followed by an untimed comparison of all 29,160 labeled distances and the certified data. Both were warmed first and alternated order for 5 paired runs on the same cloud host, same Lean v4.37.1. Timing includes creation of transition arrays and the BFS, but not compiler/startup or post-run equality checks. Raw data: [lean.csv](benchmarks/lean.csv).

| Metric | Direct sticker median (range) | Factored median (range) | Speedup |
|---|---:|---:|---:|
| QTM (R,U,r,u) | 1.452 s (1.417–1.485 s) | 80.136 ms (79.659–80.372 ms) | 18.13× |
| FTM (plus R²,U²) | 2.127 s (2.117–2.143 s) | 108.377 ms (107.563–110.394 ms) | 19.62× |

Elapsed computation only; CPU and per-run RSS not collected. These are the two implementations within this repository, not speed comparisons against a previous published solver, full build, or full 3×3×3 group enumeration. The distance certificate is checked independently of these timings.

Run the dedicated CI-equivalent `bash audit.sh` with the pinned checker first on PATH. GitHub Actions separately rebuilds and audits the delivered source.
