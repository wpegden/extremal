import Tablet.AffineProfileDefectMonotone
import Tablet.AffineProfileExtremal
import Tablet.AffineProfileShift
import Tablet.AffineRankPivot
import Tablet.CoordinateSlice
import Tablet.DeleteCoordinate
import Tablet.FixedCoordinateSliceDeletion
import Tablet.FullProfileConstruction
import Tablet.IsProfile
import Tablet.LabelFamily
import Tablet.ProfileBaseCount
import Tablet.ProfileCountPascal
import Tablet.ProfileDecrement
import Tablet.ProfileSliceDecomposition
import Tablet.ProfileSliceRankBound
import Tablet.ShiftedAffineSliceRecurrence
import Tablet.SupportRows

-- [TABLET NODE: AffineProfileStrictEquality]
theorem AffineProfileStrictEquality {F : Type} [Field F] {s n : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat) (r : Nat)
    (C : Finset (Fin (n + 1) → F))
    (hs : 0 < s)
    (hregime : s = 1 ∨ ∀ i, (L.labels i).card = 1)
    (hweight : 2 ≤ ∑ i, k i)
    (hr : 2 * (∑ i, k i) < r)
    (hrank :
      AffineRank ({ rowCount := n + 1, columns := C } : VectorFamily F) ≤
        r + AffineProfileShift L)
    (hprofile : ∀ x ∈ C, IsProfile L k x)
    (hextremal :
      C.card =
        AffineProfileExtremal L (r + AffineProfileShift L)
          {k' | k' = k})
    (hdefect :
      AffineProfileExtremal L (r + AffineProfileShift L)
            {k' | k' = k} -
          ProfileBaseCount L r k =
        AffineProfileExtremal L (r - 1 + AffineProfileShift L)
              {k' | k' = k} -
            ProfileBaseCount L (r - 1) k)
    (hinduction : ∀ i, 0 < k i →
      AffineProfileExtremal L (r - 1 + AffineProfileShift L)
            {k' | k' = ProfileDecrement k i} =
          ProfileBaseCount L (r - 1) (ProfileDecrement k i) ∧
        AffineProfileExtremal L (r - 2 + AffineProfileShift L)
            {k' | k' = ProfileDecrement k i} =
          ProfileBaseCount L (r - 2) (ProfileDecrement k i) ∧
        ∀ D : VectorFamily F,
          AffineRank D ≤ r - 1 + AffineProfileShift L →
          (∀ x ∈ D.columns, IsProfile L (ProfileDecrement k i) x) →
          D.columns.card =
              ProfileBaseCount L (r - 1) (ProfileDecrement k i) →
          (SupportRows D).card = r - 1) :
    AffineProfileExtremal L (r + AffineProfileShift L) {k' | k' = k} =
        ProfileBaseCount L r k ∧
      (SupportRows
        ({ rowCount := n + 1, columns := C } : VectorFamily F)).card = r ∧
      ∃ p : Fin (n + 1),
        (CoordinateSlice C p 0).Nonempty ∧
        (CoordinateSlice C p 0).card =
          AffineProfileExtremal L (r - 1 + AffineProfileShift L)
            {k' | k' = k} ∧
        (∀ i, 0 < k i → ∀ a ∈ L.labels i,
          (CoordinateSlice C p a).card =
            ProfileBaseCount L (r - 1) (ProfileDecrement k i)) ∧
        ∃ S₀ : Finset (Fin n),
          S₀.card = r - 1 ∧
          (∀ i, 0 < k i → ∀ a ∈ L.labels i,
            SupportRows
                (DeleteCoordinate (CoordinateSlice C p a) p) = S₀) ∧
          SupportRows (DeleteCoordinate (CoordinateSlice C p 0) p) ⊆ S₀ := by
-- BODY
  sorry
