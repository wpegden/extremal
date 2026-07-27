import Tablet.AffineProfileExtremal
import Tablet.AffineRankSandwich
import Tablet.AttainableCardinalities
import Tablet.CIdealBound
import Tablet.CoordinateRestriction
import Tablet.ExactProfileCount
import Tablet.IsProfile
import Tablet.LabelFamily
import Tablet.LengthMonotonicity
import Tablet.ProfileBox
import Tablet.ProfileBoxSum
import Tablet.ProfileExtremal
import Tablet.ProfileProjection

-- [TABLET NODE: ExactProfileExtremalSandwich]
theorem ExactProfileExtremalSandwich {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (r : Nat) (k : Fin s → Nat) :
    AffineProfileExtremal L r {h | h = k} ≤
        ProfileExtremal L r {h | h = k} ∧
      ProfileExtremal L r {h | h = k} ≤
        AffineProfileExtremal L (r + 1) {h | h = k} := by
-- BODY
  sorry
