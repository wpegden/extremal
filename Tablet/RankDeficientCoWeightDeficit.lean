import Tablet.AttainableCardinalities
import Tablet.CoWeightExtremal
import Tablet.CoWeightIdealEquality
import Tablet.CoWeightLayerSize
import Tablet.CoWeightLayerEstimates
import Tablet.ExactCoWeightCount
import Tablet.LengthMonotonicity
import Tablet.LinearRank

-- [TABLET NODE: RankDeficientCoWeightDeficit]
theorem RankDeficientCoWeightDeficit
    (F : Type) [Field F] [Fintype F] (C : VectorFamily F) (r k : Nat)
    (hq : Fintype.card F ≠ 2) (hk : 1 ≤ k)
    (hlarge : 3 * (Fintype.card F) ^ 2 * k ≤ r)
    (hcols : ∀ x ∈ C.columns, CoWeight x = k)
    (hrank : LinearRank C < r) :
    C.columns.card <
      CoWeightLayerSize (Fintype.card F) r k := by
-- BODY
  sorry
