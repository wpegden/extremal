import Tablet.AffineRank
import Tablet.CoordinateSlice
import Tablet.DeleteCoordinate

-- [TABLET NODE: FixedCoordinateSliceDeletion]
theorem FixedCoordinateSliceDeletion {F : Type} [Field F] {n : Nat}
    (C : Finset (Fin (n + 1) → F)) (p : Fin (n + 1)) (a : F) :
    (DeleteCoordinate (CoordinateSlice C p a) p).columns.card =
        (CoordinateSlice C p a).card ∧
      AffineRank (DeleteCoordinate (CoordinateSlice C p a) p) =
        AffineRank
          { rowCount := n + 1
            columns := CoordinateSlice C p a } := by
-- BODY
  sorry
