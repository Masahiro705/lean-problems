#!/usr/bin/env python3
"""Translate validated JSON to a standalone kernel-checked Lean witness."""
import argparse
import json
from pathlib import Path

from search import verify


def render(blocks):
    score, _ = verify(blocks)
    j = blocks[-1][0]
    ids = range(len(blocks))
    definitions = "\n".join(
        f"def p{i} : Block := ({end}, {row})" for i, (end, row) in enumerate(blocks)
    )
    rows = "\n".join(
        f"private theorem row{i} : rowOK p{i} = true := by decide +kernel" for i in ids
    )
    proofs = "\n".join(f"  · exact row{i}" for i in ids)
    cast = "Rat.cast_div, Rat.cast_ofNat"
    if score < 0:
        cast += ", Rat.cast_neg"
    return f"""module

public import Gamma796.Fast

@[expose] public section

/-! The search supplies only these integers. Every ordered pair and the
entire rational score are checked again by the Lean kernel. Splitting the
rows into declarations keeps the reduction cache bounded. -/

namespace Erdos796

open FiniteCertificate

namespace Witness{j}

{definitions}

def blocks : List Block := [{', '.join('p' + str(i) for i in ids)}]

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def rowOK (b : Block) : Bool := blocks.all fun c => scan 0 0 (b.2 ×ˢ c.2)

{rows}

theorem checked : checkBlocks blocks = true := by
  apply List.all_eq_true.mpr
  intro b hb
  change rowOK b = true
  simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with {' | '.join('rfl' for _ in ids)}
{proofs}

theorem value : score {j} (fiber blocks) = {score.numerator} / {score.denominator} := by
  decide +kernel

end Witness{j}

theorem lower{j} : ({score.numerator} : ℝ) / {score.denominator} ≤ Gamma := by
  simpa only [{cast}] using
    blocks_le_Gamma Witness{j}.checked Witness{j}.value

end Erdos796
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    args = parser.parse_args()
    print(render(json.loads(args.file.read_text(encoding="utf-8"))), end="")
