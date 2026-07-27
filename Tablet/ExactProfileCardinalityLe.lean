import Tablet.AttainableCardinalities
import Tablet.CoordinateRestriction
import Tablet.ExactProfileCount
import Tablet.ExactProfileUnique
import Tablet.IsProfileUnion
import Tablet.LengthMonotonicity
import Tablet.ProfileBox
import Tablet.ProfileBoxSum
import Tablet.ProfileExtremal
import Tablet.ProfileProjection

-- [TABLET NODE: ExactProfileCardinalityLe]
theorem ExactProfileCardinalityLe
    {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (r : Nat) (k : Fin s → Nat)
    (C : VectorFamily F)
    (hrank : LinearRank C ≤ r)
    (hprofile : ∀ x ∈ C.columns, IsProfile L k x) :
    C.columns.card ≤ ProfileExtremal L r {h | h = k} := by
-- BODY
  sorry
