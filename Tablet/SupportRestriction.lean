import Tablet.SupportRows
import Tablet.VectorFamily

-- [TABLET NODE: SupportRestriction]
noncomputable def SupportRestriction
    {F : Type} [Zero F] (C : VectorFamily F) : VectorFamily F := by
-- BODY
  classical
  let e :
      {i : Fin C.rowCount // i ∈ SupportRows C} ≃
        Fin (SupportRows C).card :=
    (Fintype.equivFin {i : Fin C.rowCount // i ∈ SupportRows C}).trans
      (Equiv.cast (congrArg Fin (Fintype.card_coe (SupportRows C))))
  let restrict :
      (Fin C.rowCount → F) → (Fin (SupportRows C).card → F) :=
    fun x j => x (e.symm j).1
  exact
    { rowCount := (SupportRows C).card
      columns := C.columns.image restrict }
