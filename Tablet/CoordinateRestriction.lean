import Tablet.LinearRank
import Mathlib.LinearAlgebra.Dimension.Constructions

-- [TABLET NODE: CoordinateRestriction]
theorem CoordinateRestriction {F : Type} [Field F] (C : VectorFamily F) :
    ∃ f : Fin (LinearRank C) → Fin C.rowCount,
      Function.Injective f ∧
      Function.Injective
        (fun x :
          Submodule.span F (C.columns : Set (Fin C.rowCount → F)) =>
          fun i => (x.1 : Fin C.rowCount → F) (f i)) := by
-- BODY
  sorry
