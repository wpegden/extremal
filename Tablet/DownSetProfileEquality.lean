import Tablet.CoordinateRestriction
import Tablet.ExactProfileCount
import Tablet.IsProfile
import Tablet.IsProfileUnion
import Tablet.LabelFamily
import Tablet.LengthMonotonicity
import Tablet.LinearRank
import Tablet.ProfileCountSum
import Tablet.ProfileExtremal
import Tablet.ProfileProjection
import Mathlib.Order.UpperLower.Basic

-- [TABLET NODE: DownSetProfileEquality]
theorem DownSetProfileEquality {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (r : Nat) (S : Set (Fin s → Nat))
    (hS : IsLowerSet S) :
    ProfileExtremal L r S = ProfileCountSum L r S := by
-- BODY
  sorry
