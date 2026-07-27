import Tablet.CoWeight
import Tablet.CoWeightLayerEstimates
import Tablet.CoWeightLayerSize
import Tablet.ExactCoWeightCount
import Tablet.RowHyperplaneEncoding
import Tablet.WeightedZeroSetLYM

-- [TABLET NODE: CoordinateHyperplaneBound]
theorem CoordinateHyperplaneBound
    (F : Type) [Field F] [Fintype F] (C : VectorFamily F) (r k : Nat)
    (hq : Fintype.card F ≠ 2) (hk : 1 ≤ k)
    (hlarge : 3 * (Fintype.card F) ^ 2 * k ≤ r)
    (E : RowHyperplaneEncoding C r k)
    (hcoordinate : ∀ i : Fin C.rowCount,
      E.normal i = 0 ∨
        Set.ncard {j : Fin r | E.normal i j ≠ 0} = 1) :
    C.columns.card ≤
        CoWeightLayerSize (Fintype.card F) r k ∧
      (C.columns.card =
          CoWeightLayerSize (Fintype.card F) r k →
        C.rowCount = r ∧
          ∀ x : Fin C.rowCount → F,
            x ∈ C.columns ↔ CoWeight x = k) := by
-- BODY
  sorry
