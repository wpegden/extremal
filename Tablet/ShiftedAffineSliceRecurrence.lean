import Tablet.AffineProfileExtremal
import Tablet.AffineProfileShift
import Tablet.AffineRankSandwich
import Tablet.CIdealBound
import Tablet.FixedCoordinateSliceDeletion
import Tablet.FullProfileConstruction
import Tablet.IsProfile
import Tablet.IsProfileUnion
import Tablet.LabelFamily
import Tablet.ProfileBaseCount
import Tablet.ProfileDecrement
import Tablet.ProfileExtremal
import Tablet.ProfileSliceDecomposition
import Tablet.ProfileSliceRankBound
import Tablet.SupportRows

-- [TABLET NODE: ShiftedAffineSliceRecurrence]
theorem ShiftedAffineSliceRecurrence {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat) (r : Nat)
    (hs : 0 < s)
    (hregime : s = 1 ∨ ∀ i, (L.labels i).card = 1)
    (hweight : 2 ≤ ∑ i, k i)
    (hr : (∑ i, k i) + 1 ≤ r) :
    AffineProfileExtremal L (r + AffineProfileShift L) {k' | k' = k} ≤
      AffineProfileExtremal L (r - 1 + AffineProfileShift L) {k' | k' = k} +
        ∑ i ∈ Finset.univ.filter (fun i => 0 < k i),
          (L.labels i).card *
            AffineProfileExtremal L (r - 1 + AffineProfileShift L)
              {k' | k' = ProfileDecrement k i} := by
-- BODY
  sorry
