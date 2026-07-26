import Tablet.CoWeight
import Tablet.CoordinateRestriction
import Tablet.DualKernelIndependence
import Tablet.LinearRank
import Tablet.RowHyperplaneEncoding

-- [TABLET NODE: ExistsRowHyperplaneEncoding]
theorem ExistsRowHyperplaneEncoding
    (F : Type) [Field F] [Fintype F] (C : VectorFamily F) (r k : Nat)
    (hrank : LinearRank C = r)
    (hcols : ∀ x ∈ C.columns, CoWeight x = k)
    (hnonempty : C.columns.Nonempty) :
    Nonempty (RowHyperplaneEncoding C r k) := by
-- BODY
  sorry
