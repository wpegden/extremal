import Tablet.VectorFamily
import Mathlib.LinearAlgebra.Dimension.Constructions

-- [TABLET NODE: AffineRank]
noncomputable def AffineRank {F : Type} [Field F] (C : VectorFamily F) : Nat :=
-- BODY
  Module.finrank F
    (Submodule.span F
      ((fun x : Fin C.rowCount → F => ((1 : F), x)) ''
        (C.columns : Set (Fin C.rowCount → F))))
