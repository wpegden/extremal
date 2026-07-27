import Tablet.CoWeight
import Tablet.CoWeightLayerEstimates
import Tablet.CoWeightLayerSize
import Tablet.HyperplaneCoWeightLowerBound
import Tablet.RowHyperplaneEncoding

-- [TABLET NODE: NoncoordinateHyperplaneDeficit]
theorem NoncoordinateHyperplaneDeficit
    (F : Type) [Field F] [Fintype F] (C : VectorFamily F) (r k : Nat)
    (hq : Fintype.card F ≠ 2) (hk : 1 ≤ k)
    (hlarge : 3 * (Fintype.card F) ^ 2 * k ≤ r)
    (E : RowHyperplaneEncoding C r k)
    (hnoncoordinate :
      ∃ i : Fin C.rowCount,
        2 ≤ Set.ncard {j : Fin r | E.normal i j ≠ 0}) :
    C.columns.card <
      CoWeightLayerSize (Fintype.card F) r k := by
-- BODY
  sorry
