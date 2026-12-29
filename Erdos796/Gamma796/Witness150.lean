module

public import Gamma796.Fast

@[expose] public section

/-! The search supplies only these integers. Every ordered pair and the
entire rational score are checked again by the Lean kernel. Splitting the
rows into declarations keeps the reduction cache bounded. -/

namespace Erdos796

open FiniteCertificate

namespace Witness150

def p0 : Block := (4, [1, 2, 3])
def p1 : Block := (9, [1, 3, 4, 5, 6, 7])
def p2 : Block := (19, [2, 3, 5, 7, 8, 9, 10, 11, 13, 17, 19])
def p3 : Block := (22, [1, 3, 5, 7, 11, 13, 14, 16, 17, 18, 19, 20])
def p4 : Block := (32, [1, 2, 7, 8, 13, 15, 17, 18, 19, 20, 21, 22, 23, 25, 27, 29, 31])
def p5 : Block := (38, [1, 4, 6, 11, 15, 17, 19, 21, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 37])
def p6 : Block := (54, [1, 4, 7, 11, 15, 19, 23, 25, 26, 27, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 47, 53])
def p7 : Block := (76, [1, 4, 7, 15, 17, 19, 22, 25, 26, 27, 29, 31, 32, 35, 36, 37, 38, 39, 40, 41, 42, 43, 46, 47, 51, 53, 55, 59, 61, 67, 71, 73])
def p8 : Block := (84, [1, 5, 12, 17, 19, 22, 27, 28, 37, 39, 41, 43, 47, 49, 50, 51, 52, 53, 55, 58, 59, 61, 62, 64, 65, 67, 69, 71, 72, 73, 74, 76, 77, 79, 83])
def p9 : Block := (86, [1, 5, 13, 22, 23, 29, 31, 32, 34, 37, 41, 43, 45, 47, 49, 52, 53, 56, 57, 59, 61, 66, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 83, 85])
def p10 : Block := (92, [1, 5, 11, 13, 24, 29, 31, 34, 37, 42, 45, 46, 47, 49, 50, 52, 53, 57, 59, 61, 64, 67, 69, 71, 73, 74, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89])
def p11 : Block := (114, [3, 7, 13, 20, 23, 24, 25, 29, 34, 37, 42, 47, 49, 53, 55, 57, 59, 61, 62, 64, 65, 67, 71, 73, 74, 76, 77, 79, 81, 82, 83, 85, 86, 87, 88, 89, 90, 92, 93, 97, 99, 101, 103, 107, 109, 113])
def p12 : Block := (124, [1, 4, 7, 15, 19, 22, 29, 32, 37, 39, 41, 43, 53, 55, 59, 61, 62, 63, 67, 68, 69, 70, 71, 73, 74, 79, 81, 83, 89, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 107, 108, 109, 112, 113, 114, 115])
def p13 : Block := (146, [1, 7, 12, 19, 22, 27, 31, 34, 37, 39, 43, 53, 59, 61, 64, 67, 71, 73, 74, 75, 79, 82, 83, 85, 87, 89, 91, 92, 94, 95, 97, 98, 99, 101, 103, 107, 109, 112, 113, 114, 115, 116, 119, 120, 121, 123, 124, 125, 126, 127, 129, 130, 131, 137, 139])
def p14 : Block := (150, [3, 11, 14, 17, 20, 23, 31, 41, 45, 48, 57, 58, 61, 71, 77, 79, 81, 83, 85, 86, 89, 94, 95, 97, 101, 103, 104, 106, 107, 109, 111, 113, 117, 118, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 136, 137, 138, 139, 142, 143, 145, 146, 147, 148, 149, 150])

def blocks : List Block := [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14]

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def rowOK (b : Block) : Bool := blocks.all fun c => scan 0 0 (b.2 ×ˢ c.2)

private theorem row0 : rowOK p0 = true := by decide +kernel
private theorem row1 : rowOK p1 = true := by decide +kernel
private theorem row2 : rowOK p2 = true := by decide +kernel
private theorem row3 : rowOK p3 = true := by decide +kernel
private theorem row4 : rowOK p4 = true := by decide +kernel
private theorem row5 : rowOK p5 = true := by decide +kernel
private theorem row6 : rowOK p6 = true := by decide +kernel
private theorem row7 : rowOK p7 = true := by decide +kernel
private theorem row8 : rowOK p8 = true := by decide +kernel
private theorem row9 : rowOK p9 = true := by decide +kernel
private theorem row10 : rowOK p10 = true := by decide +kernel
private theorem row11 : rowOK p11 = true := by decide +kernel
private theorem row12 : rowOK p12 = true := by decide +kernel
private theorem row13 : rowOK p13 = true := by decide +kernel
private theorem row14 : rowOK p14 = true := by decide +kernel

theorem checked : checkBlocks blocks = true := by
  apply List.all_eq_true.mpr
  intro b hb
  change rowOK b = true
  simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14

theorem value : score 150 (fiber blocks) = 4043305624291 / 6378352013250 := by
  decide +kernel

end Witness150

theorem lower150 : (4043305624291 : ℝ) / 6378352013250 ≤ Gamma := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    blocks_le_Gamma Witness150.checked Witness150.value

end Erdos796
