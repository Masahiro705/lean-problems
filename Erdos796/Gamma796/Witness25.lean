module

public import Gamma796.Fast

@[expose] public section

namespace Erdos796

open FiniteCertificate

def blocks25 : List Block := [
  (4, [1, 2, 3]),
  (9, [1, 3, 4, 5, 6, 7]),
  (19, [2, 3, 5, 7, 8, 9, 10, 11, 13, 17, 19]),
  (24, [1, 3, 8, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23]),
  (25, [1, 3, 8, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25])]

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem compatible25 : checkBlocks blocks25 = true := by decide +kernel

theorem score25 : score 25 (fiber blocks25) = 283 / 700 := by decide +kernel

theorem lower25 : (283 : ℝ) / 700 ≤ Gamma := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    blocks_le_Gamma compatible25 score25

end Erdos796
