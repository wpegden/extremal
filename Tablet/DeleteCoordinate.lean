import Tablet.VectorFamily
import Mathlib.Data.Fin.Tuple.Finset

-- [TABLET NODE: DeleteCoordinate]
noncomputable def DeleteCoordinate {F : Type} {n : Nat}
    (C : Finset (Fin (n + 1) → F)) (p : Fin (n + 1)) :
    VectorFamily F := by
-- BODY
  classical
  exact
    { rowCount := n
      columns := C.image (fun x => p.removeNth x) }
