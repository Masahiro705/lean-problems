import RubikRU.EdgeGeometry
import RubikRU.Solver

namespace RubikRU
theorem canonical_structure :
    Nonempty (stickerGroup ≃* (Multiplicative (Fin 5 → ZMod 3) ⋊[canonicalAction] Equiv.Perm (Fin 5))) :=
  ⟨canonicalIso⟩
end RubikRU
