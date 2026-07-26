import Tablet.VectorFamily
import Mathlib.Data.Finset.Pi

-- [TABLET NODE: SupportRows]
noncomputable def SupportRows {F : Type} [Zero F] (C : VectorFamily F) :
    Finset (Fin C.rowCount) := by
-- BODY
  classical
  exact Finset.univ.filter fun i => ∃ x ∈ C.columns, x i ≠ 0
