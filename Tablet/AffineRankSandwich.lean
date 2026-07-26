import Tablet.AffineRank
import Tablet.LinearRank

-- [TABLET NODE: AffineRankSandwich]
theorem AffineRankSandwich {F : Type} [Field F] (C : VectorFamily F) :
    LinearRank C ≤ AffineRank C ∧ AffineRank C ≤ LinearRank C + 1 := by
-- BODY
  sorry
