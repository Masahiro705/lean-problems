import Jyoya.Problem3

namespace Jyoya.Problem3.Audit
open Affine
noncomputable section

/-- Concrete instantiation on the ordinary real plane. -/
theorem example_plane :
    ∃ T : Triangle ℝ (EuclideanSpace ℝ (Fin 2)), dist (T.points 0) (T.points 1) = 3 ∧
      dist (T.points 0) (T.points 2) = 4 ∧
      (∃! d, Given T d) ∧ ∀ d, Given T d → Result (T.points 0) (T.points 1) (T.points 2) d := by
  let A : EuclideanSpace ℝ (Fin 2) := 0
  let B : EuclideanSpace ℝ (Fin 2) := !₂[3,0]
  let C : EuclideanSpace ℝ (Fin 2) := !₂[0,4]
  have hab : dist A B = 3 := by
    simp [A, B, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hac : dist A C = 4 := by
    simp [A, C, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hne : A ≠ B := dist_pos.mp (by rw [hab]; norm_num)
  have hn : ¬ Collinear ℝ ({A,B,C} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hc
    have he : C ∈ line[ℝ,A,B] := hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne
    obtain ⟨k,hk⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp he
    have hx := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hk
    norm_num [AffineMap.lineMap_apply, A, B, C] at hx
  let T : Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨![A,B,C], affineIndependent_iff_not_collinear_set.mpr hn⟩
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨by simp⟩
  exact ⟨T, hab, hac, Jyoya.Problem3.full A B C hn (by linarith)⟩

end
end Jyoya.Problem3.Audit
