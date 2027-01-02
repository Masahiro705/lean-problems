# Verification

See [the extended audit](VERIFY-ASYMPTOTICS.md) for the current asymptotic and lattice theorems. The figures below describe the original all-roll result.

## Original verification (2027-01-02 JST)

- Lean 4.37.1, Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, exact package lock. Build completed: 7,339 jobs; 11 project modules (1,422 physical lines including the 152 KB generated row table) and umbrella root.
- 84 public theorems enumerated from source. All `#print axioms` reports checked at trust level 0. The endpoint `only_four`, converse strict result `all_other` and exact counts use only `propext`, `Classical.choice`, `Quot.sound`. Row transition certificate `row_succ` uses only `propext`. No additional assumptions, `sorry`, native evaluation assumption, or trusted external numerical certificate.
- 5,464 imported modules and 49,010 reachable kernel declarations inspected across types, opaque bodies and recursor rules. Eight explicit proof-body paths connect the endpoint and finite/infinite parts to the semantic model, arithmetic, Fourier identity and polynomial bounds.
- Exported all 84 roots via Lean's named-root NDJSON exporter. Independently versioned con-leche (4.38.0-rc2) accepted **47,779 declarations**, `--verified`; 9.9 s wall including parse (9.1 s checking), peak RSS 3.36 GiB.
- Independent Python check: separately convolve the two marginal dice distributions, compare with convolution of the signed difference distribution, and verify all n=1..128. Exact four-roll counts agree. This is a regression, not the infinite proof. The Lean finite certificate checks n≤31; analytic proof checks n≥32.

## Same-output experimental comparison

Both evaluators are from this project, not the authors' unpublished finite computation. Seven paired alternating runs on the same cloud host, same Lean, same n and exact signed integer output, warmed before measurement, in-process `lean --run scripts/Bench.lean n 7`. Compiler/startup and kernel proof replay are excluded. Raw nanoseconds and outputs in [lean.csv](benchmarks/lean.csv). Medians and per-side min–max, milliseconds:

| n | Reference median (range) | Shift-and-add median (range) | Speedup |
|---:|---:|---:|---:|
| 8 | 2.743 (2.652–2.942) | 0.877 (0.816–1.257) | 3.13× |
| 16 | 11.566 (11.291–11.815) | 3.569 (3.536–3.728) | 3.24× |
| 31 | 60.098 (58.798–74.712) | 17.684 (17.525–18.441) | 3.40× |
| 64 | 433.188 (412.062–475.792) | 87.435 (87.073–111.523) | 4.95× |
| 128 | 3224.953 (3165.090–3335.306) | 412.414 (404.414–425.900) | 7.82× |

The benchmark measured elapsed computation time only; CPU/RSS by individual run were not collected. The theorem `fasterDifference_eq` guarantees equal outputs for all n, not just samples. The paper's 58,116 finite cases and this proof's 31 finite cases are different proof strategies; the count reduction (about 1,875-fold) is not a measured speedup of the paper or of the full Lean build.

To reproduce, install the pinned checker on PATH, run `bash audit.sh`, and use the benchmark command above. GitHub Actions provides the independently scheduled build, audit and replay.
