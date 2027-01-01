import RubikRU.FullCube

namespace RubikRU

def edgeCorner (i : Fin 12) : V3 :=
  ![(1,1,0),(1,0,-1),(1,-1,0),(1,0,1),(0,1,1),(-1,1,0),(0,1,-1),
    (0,-1,1),(-1,-1,0),(0,-1,-1),(-1,0,1),(-1,0,-1)] i

-- Standard edge orientation: first normal is vertical if present,
-- otherwise front/back. The second is the other outward normal.
def edgeNormal (i : Fin 12) (k : Fin 2) : V3 :=
  let (x,y,z) := edgeCorner i
  if y ≠ 0 then
    if k=0 then (0,y,0) else if x≠0 then (x,0,0) else (0,0,z)
  else if k=0 then (0,0,z) else (x,0,0)

def edgeOnFace (m : Fin 2) (i : Fin 12) : Prop :=
  if m=0 then (edgeCorner i).1=1 else (edgeCorner i).2.1=1

instance (m : Fin 2) (i : Fin 12) : Decidable (edgeOnFace m i) := by
  unfold edgeOnFace; infer_instance

def edgeExtended (m : Fin 2) (i : Fin 12) : Fin 12 :=
  if h : i.val<7 then
    let j := (if m=0 then edgeR else edgeU) (⟨i.val,h⟩ : Fin 7)
    ⟨j.val,by omega⟩
  else i

theorem edge_geometry_position (m : Fin 2) (i : Fin 12) :
    edgeCorner (edgeExtended m i) = if edgeOnFace m i then rotate m (edgeCorner i) else edgeCorner i := by
  revert m i
  decide +kernel

/-- R/U preserve the local edge orientation; no edge flip is possible. -/
theorem edge_geometry_orientation (m : Fin 2) (i : Fin 12) (k : Fin 2) :
    edgeNormal (edgeExtended m i) k = if edgeOnFace m i then rotate m (edgeNormal i k) else edgeNormal i k := by
  revert m i k
  decide +kernel

theorem fixed_edges (m : Fin 2) (i : Fin 12) (h : 7 ≤ i.val) : edgeExtended m i = i := by
  simp [edgeExtended, show ¬i.val<7 by omega]

theorem edge_geometry_injective : Function.Injective (fun s : Fin 12 × Fin 2 => (edgeCorner s.1, edgeNormal s.1 s.2)) := by
  intro a b
  revert a b
  decide +kernel

end RubikRU
