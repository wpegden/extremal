import Tablet.VectorFamily
import Mathlib.LinearAlgebra.Dimension.Constructions

-- [TABLET NODE: LinearRank]
noncomputable def LinearRank {F : Type} [Field F] (C : VectorFamily F) : Nat :=
-- BODY
  Module.finrank F (Submodule.span F (C.columns : Set (Fin C.rowCount → F)))
