import Tablet.CoordinateRestriction
import Tablet.ExactProfileCount
import Tablet.IsDownSet
import Tablet.LengthMonotonicity
import Tablet.ProfileCountSum
import Tablet.ProfileExtremal
import Tablet.ProfileProjection

-- [TABLET NODE: DownSetProfileEquality]
theorem DownSetProfileEquality {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (r : Nat) (S : Set (Fin s → Nat))
    (hS : IsDownSet S) :
    ProfileExtremal L r S = ProfileCountSum L r S := by
-- BODY
  sorry
