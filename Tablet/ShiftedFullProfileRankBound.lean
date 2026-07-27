import Tablet.FullProfileFamily
import Tablet.IsProfile
import Tablet.IsShiftedProfile
import Tablet.LabelFamily
import Tablet.LinearRank

-- [TABLET NODE: ShiftedFullProfileRankBound]
theorem ShiftedFullProfileRankBound {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (r : Nat) (k : Fin s → Nat)
    (hshifted : IsShiftedProfile L k) :
    (∀ x ∈ (FullProfileFamily L (r + 1) k).columns,
        ∑ j, x j = 0) ∧
      LinearRank (FullProfileFamily L (r + 1) k) ≤ r := by
-- BODY
  sorry
