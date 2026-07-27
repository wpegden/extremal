import Tablet.IsProfile
import Tablet.VectorFamily

-- [TABLET NODE: ProfilePart]
noncomputable def ProfilePart
    {F : Type} [Zero F] {s : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat) (C : VectorFamily F) :
    VectorFamily F := by
-- BODY
  classical
  exact
    { rowCount := C.rowCount
      columns := C.columns.filter fun x => IsProfile L k x }
