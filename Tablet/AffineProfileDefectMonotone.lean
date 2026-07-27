import Tablet.AffineProfileExtremal
import Tablet.AffineRankSandwich
import Tablet.AttainableCardinalities
import Tablet.CIdealBound
import Tablet.ExactProfileCardinalityLe
import Tablet.AffineProfileShift
import Tablet.FullProfileConstruction
import Tablet.FullProfileFamily
import Tablet.IsProfileUnion
import Tablet.LabelFamily
import Tablet.ProfileBaseCount
import Tablet.ProfileCountPascal
import Tablet.ProfileDecrement
import Tablet.ShiftedAffineSliceRecurrence

-- [TABLET NODE: AffineProfileDefectMonotone]
theorem AffineProfileDefectMonotone {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat) (r : Nat)
    (hs : 0 < s)
    (hregime : s = 1 ∨ ∀ i, (L.labels i).card = 1)
    (hweight : 2 ≤ ∑ i, k i)
    (hr : (∑ i, k i) + 1 ≤ r)
    (hsmaller : ∀ i, 0 < k i →
      AffineProfileExtremal L (r - 1 + AffineProfileShift L)
          {k' | k' = ProfileDecrement k i} =
        ProfileBaseCount L (r - 1) (ProfileDecrement k i)) :
    ProfileBaseCount L r k ≤
        AffineProfileExtremal L (r + AffineProfileShift L) {k' | k' = k} ∧
      ProfileBaseCount L (r - 1) k ≤
        AffineProfileExtremal L (r - 1 + AffineProfileShift L)
          {k' | k' = k} ∧
      AffineProfileExtremal L (r + AffineProfileShift L) {k' | k' = k} -
          ProfileBaseCount L r k ≤
        AffineProfileExtremal L (r - 1 + AffineProfileShift L)
            {k' | k' = k} -
          ProfileBaseCount L (r - 1) k := by
-- BODY
  sorry
