import Tablet.CoordinateCountProjection
import Tablet.CoordinateRestriction
import Tablet.ExactWeightCount
import Tablet.LengthMonotonicity
import Tablet.LinearRank
import Tablet.WeightExtremal

-- [TABLET NODE: WeightIdealEquality]
theorem WeightIdealEquality (F : Type) [Field F] [Fintype F]
    (r k : Nat) :
    WeightExtremal F r {i | i ≤ k} =
      ∑ i ∈ Finset.range (k + 1),
        r.choose i * (Fintype.card F - 1) ^ i := by
-- BODY
  sorry
