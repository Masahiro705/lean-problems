module

public import Gamma796.Witness150
public import Gamma796.Exact
public import Gamma796.NumericUpper

@[expose] public section

namespace Erdos796

/-- At q² replace 1 by the two fresh squares 151² and 157².
Beyond that cutoff the strict improvement theorem still applies. -/
theorem lower_improved :
    (99669818685162109 : ℝ) / 157219998774599250 < Gamma := by
  have hc := FiniteCertificate.blocks_compatible Witness150.checked 150
  obtain ⟨V,hV,hgain⟩ := prefixScore_add_squares hc (p := 151) (q := 157)
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)
  have h := hgain.trans_lt (prefixScore_lt_Gamma hV)
  rw [← FiniteCertificate.cast_score, Witness150.value] at h
  norm_num at h ⊢
  exact h

theorem Gamma_bounds_improved :
    (99669818685162109 : ℝ) / 157219998774599250 < Gamma ∧ Gamma < 31 / 8 :=
  ⟨lower_improved, Gamma_lt_31_div_8⟩

end Erdos796
