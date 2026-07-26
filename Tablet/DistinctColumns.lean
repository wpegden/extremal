import Tablet.VectorFamily

-- [TABLET NODE: DistinctColumns]
theorem DistinctColumns {F : Type} (C : VectorFamily F) :
    Function.Injective (fun x : ↥C.columns => (x.1 : Fin C.rowCount → F)) := by
-- BODY
  intro x y h
  exact Subtype.ext h
