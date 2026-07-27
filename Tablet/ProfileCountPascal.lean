import Tablet.ExactProfileCount
import Tablet.FixedCoordinateSliceDeletion
import Tablet.IsProfile
import Tablet.LabelFamily
import Tablet.LabelProduct
import Tablet.ProfileDecrement
import Tablet.ProfileMultinomial
import Tablet.ProfileSliceDecomposition

-- [TABLET NODE: ProfileCountPascal]
theorem ProfileCountPascal {F : Type} [Field F] {s n : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat) :
    ProfileMultinomial (n + 1) k * LabelProduct L k =
      ProfileMultinomial n k * LabelProduct L k +
        ∑ i ∈ Finset.univ.filter (fun i => 0 < k i),
          (L.labels i).card *
            (ProfileMultinomial n (ProfileDecrement k i) *
              LabelProduct L (ProfileDecrement k i)) := by
-- BODY
  sorry
