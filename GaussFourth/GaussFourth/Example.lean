import GaussFourth.Product
namespace GaussFourth
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem original_example :
    legendreSym 3 385 = 1 ∧ legendreSym 5 231 = 1 ∧
    legendreSym 7 165 = 1 ∧ legendreSym 11 105 = -1 := by
  refine ⟨(legendreSym.eq_one_iff 3 (by decide)).2 ⟨1, by decide⟩,
    (legendreSym.eq_one_iff 5 (by decide)).2 ⟨1, by decide⟩,
    (legendreSym.eq_one_iff 7 (by decide)).2 ⟨2, by decide⟩, ?_⟩
  apply (legendreSym.eq_neg_one_iff 11).2
  rintro ⟨a, ha⟩
  fin_cases a <;> contradiction

end GaussFourth
