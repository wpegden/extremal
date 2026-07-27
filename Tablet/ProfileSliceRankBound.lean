import Tablet.AffineRank
import Tablet.AffineRankPivot
import Tablet.CoordinateSlice
import Tablet.FixedCoordinateSliceDeletion

-- [TABLET NODE: ProfileSliceRankBound]
theorem ProfileSliceRankBound {F : Type} [Field F] {n : Nat}
    (C : Finset (Fin (n + 1) → F)) (p : Fin (n + 1)) (a b : F)
    (hab : a ≠ b) (hb : (CoordinateSlice C p b).Nonempty) :
    AffineRank (DeleteCoordinate (CoordinateSlice C p a) p) + 1 ≤
      AffineRank
        { rowCount := n + 1
          columns := C } := by
-- BODY
  sorry
