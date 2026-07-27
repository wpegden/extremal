import Tablet.CoWeightExtremal
import Tablet.CoordinateCountProjection
import Tablet.CoordinateRestriction
import Tablet.ExactCoWeightCount
import Tablet.LengthMonotonicity
import Tablet.LinearRank

-- [TABLET NODE: CoWeightIdealEquality]
theorem CoWeightIdealEquality (F : Type) [Field F] [Fintype F]
    (r k : Nat) :
    CoWeightExtremal F r {i | i ≤ k} =
      ∑ i ∈ Finset.range (k + 1),
        r.choose i * (Fintype.card F - 1) ^ (r - i) := by
-- BODY
  sorry
