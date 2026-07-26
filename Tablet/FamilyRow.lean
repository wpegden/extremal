import Tablet.VectorFamily

-- [TABLET NODE: FamilyRow]
def FamilyRow {F : Type} (C : VectorFamily F) (i : Fin C.rowCount) :
    C.columns → F :=
-- BODY
  fun x => x.1 i
