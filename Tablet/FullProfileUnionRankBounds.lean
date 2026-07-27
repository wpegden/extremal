import Tablet.FullProfileFamily
import Tablet.FullProfileUnionFamily
import Tablet.IsShiftedProfile
import Tablet.LinearRank
import Tablet.ShiftedFullProfileRankBound
import Tablet.ZeroProfileIff

-- [TABLET NODE: FullProfileUnionRankBounds]
theorem FullProfileUnionRankBounds
    {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (S : Finset (Fin s → Nat)) (r : Nat) :
    LinearRank (FullProfileUnionFamily L r S) ≤ r ∧
      ((∀ k ∈ S.erase 0, IsShiftedProfile L k) →
        (∀ x ∈ (FullProfileUnionFamily L (r + 1) S).columns,
          ∑ j, x j = 0) ∧
        LinearRank (FullProfileUnionFamily L (r + 1) S) ≤ r) := by
-- BODY
  sorry
