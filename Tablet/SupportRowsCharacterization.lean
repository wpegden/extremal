import Tablet.SupportRows
import Mathlib.Data.Finset.Pi

-- [TABLET NODE: SupportRowsCharacterization]
theorem SupportRowsCharacterization {F : Type} [Zero F]
    (C : VectorFamily F) (i : Fin C.rowCount) :
    i ∈ SupportRows C ↔ ∃ x ∈ C.columns, x i ≠ 0 := by
-- BODY
  classical
  simp [SupportRows]
