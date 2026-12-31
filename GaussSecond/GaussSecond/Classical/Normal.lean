import GaussSecond.Classical.Forms

namespace GaussSecond.ClassicalProof

@[ext] theorem Primitive.ext {D : ℤ} {F G : Primitive D} (h : F.f = G.f) : F = G := by
  cases F; cases G; congr

/-- Representatives with a marked reflection, normalized to one of two types. -/
abbrev Normal (D : ℤ) := {F : Primitive D // F.f.b = 0 ∨ F.f.a = 2*F.f.b}

end GaussSecond.ClassicalProof
