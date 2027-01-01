import RubikRU.Metric
import RubikRU.Certificates.Q0
import RubikRU.Certificates.Q1
import RubikRU.Certificates.Q2
import RubikRU.Certificates.Q3
import RubikRU.Certificates.Q4
import RubikRU.Certificates.Q5
import RubikRU.Certificates.F0
import RubikRU.Certificates.F1
import RubikRU.Certificates.F2
import RubikRU.Certificates.F3
import RubikRU.Certificates.F4
import RubikRU.Certificates.F5

namespace RubikRU
theorem qrows (p : Fin 120) : rowCheck 4 p = true := by
  by_cases h0 : p.val < 20
  · exact qblock0 p (by omega) h0
  by_cases h1 : p.val < 40
  · exact qblock1 p (by omega) h1
  by_cases h2 : p.val < 60
  · exact qblock2 p (by omega) h2
  by_cases h3 : p.val < 80
  · exact qblock3 p (by omega) h3
  by_cases h4 : p.val < 100
  · exact qblock4 p (by omega) h4
  exact qblock5 p (by omega) p.isLt

theorem frows (p : Fin 120) : rowCheck 6 p = true := by
  by_cases h0 : p.val < 20
  · exact fblock0 p (by omega) h0
  by_cases h1 : p.val < 40
  · exact fblock1 p (by omega) h1
  by_cases h2 : p.val < 60
  · exact fblock2 p (by omega) h2
  by_cases h3 : p.val < 80
  · exact fblock3 p (by omega) h3
  by_cases h4 : p.val < 100
  · exact fblock4 p (by omega) h4
  exact fblock5 p (by omega) p.isLt

theorem qtm_exact (s : State) :
    (∃ w : List (Fin 6), allowed 4 w ∧ walk s w = solved ∧ w.length = label 4 s) ∧
    (∀ w : List (Fin 6), allowed 4 w → walk s w = solved → label 4 s ≤ w.length) :=
  exact_from_certificate 4 (Or.inl rfl) qrows s

theorem ftm_exact (s : State) :
    (∃ w : List (Fin 6), allowed 6 w ∧ walk s w = solved ∧ w.length = label 6 s) ∧
    (∀ w : List (Fin 6), allowed 6 w → walk s w = solved → label 6 s ≤ w.length) :=
  exact_from_certificate 6 (Or.inr rfl) frows s

theorem qtm_diameter :
    (∀ s : State, ∃ w : List (Fin 6), allowed 4 w ∧ walk s w = solved ∧ w.length ≤ 17) ∧
    (∃ s : State, ∀ w : List (Fin 6), allowed 4 w → walk s w = solved → 17 ≤ w.length) := by
  constructor
  · intro s
    obtain ⟨w,hw,hsol,hlen⟩ := (qtm_exact s).1
    have hb := (cell_properties (row_to_cell (qrows s.1) s.2.isLt)).1
    exact ⟨w,hw,hsol,by rw [hlen]; exact hb⟩
  · refine ⟨(21,16),?_⟩
    have h : label 4 ((21,16) : State) = 17 := by decide +kernel
    intro w hw hsol
    rw [← h]
    exact (qtm_exact (21,16)).2 w hw hsol

theorem ftm_diameter :
    (∀ s : State, ∃ w : List (Fin 6), allowed 6 w ∧ walk s w = solved ∧ w.length ≤ 14) ∧
    (∃ s : State, ∀ w : List (Fin 6), allowed 6 w → walk s w = solved → 14 ≤ w.length) := by
  constructor
  · intro s
    obtain ⟨w,hw,hsol,hlen⟩ := (ftm_exact s).1
    have hb := (cell_properties (row_to_cell (frows s.1) s.2.isLt)).1
    exact ⟨w,hw,hsol,by rw [hlen]; exact hb⟩
  · refine ⟨(2,5),?_⟩
    have h : label 6 ((2,5) : State) = 14 := by decide +kernel
    intro w hw hsol
    rw [← h]
    exact (ftm_exact (2,5)).2 w hw hsol

theorem all_states_reachable (s : State) :
    ∃ w : List (Fin 6), allowed 4 w ∧ walk solved w = s :=
  reaching_from_solved (Or.inl rfl) qrows s

theorem state_card : Fintype.card State = 29160 := by simp [State]

end RubikRU
