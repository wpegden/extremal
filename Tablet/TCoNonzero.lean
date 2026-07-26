import Tablet.CoWeight
import Tablet.CoWeightExtremal
import Tablet.CoWeightLayerSize
import Tablet.CoordinateHyperplaneBound
import Tablet.ExactCoWeightCount
import Tablet.ExistsRowHyperplaneEncoding
import Tablet.LinearRank
import Tablet.NoncoordinateHyperplaneDeficit
import Tablet.RankDeficientCoWeightDeficit
import Tablet.VectorFamily

-- [TABLET NODE: TCoNonzero]
theorem TCoNonzero
    (F : Type) [Field F] [Fintype F] (r k : Nat)
    (hq : Fintype.card F ≠ 2) (hk : 1 ≤ k)
    (hlinear : 3 * (Fintype.card F) ^ 2 * k ≤ r)
    (hquadratic : Fintype.card F * k ^ 3 ≤ r ^ 2) :
    CoWeightExtremal F r {i | i = k} =
        CoWeightLayerSize (Fintype.card F) r k ∧
      ∀ C : VectorFamily F,
        (∀ x ∈ C.columns, CoWeight x = k) →
        LinearRank C ≤ r →
        C.columns.card =
            CoWeightLayerSize (Fintype.card F) r k →
        C.rowCount = r ∧
          ∀ x : Fin C.rowCount → F,
            x ∈ C.columns ↔ CoWeight x = k := by
-- BODY
  sorry
