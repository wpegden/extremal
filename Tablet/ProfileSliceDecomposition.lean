import Tablet.CoordinateSlice
import Tablet.DeleteCoordinate
import Tablet.IsProfile
import Tablet.LabelFamily
import Tablet.ProfileDecrement

-- [TABLET NODE: ProfileSliceDecomposition]
theorem ProfileSliceDecomposition {F : Type} [Field F] {s n : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat)
    (C : Finset (Fin (n + 1) → F)) (p : Fin (n + 1))
    (hprofile : ∀ x ∈ C, IsProfile L k x) :
    C.card =
        (CoordinateSlice C p 0).card +
          ∑ i, ∑ a ∈ L.labels i, (CoordinateSlice C p a).card ∧
      (∀ x ∈ (DeleteCoordinate (CoordinateSlice C p 0) p).columns,
        IsProfile L k x) ∧
      ∀ i, 0 < k i → ∀ a ∈ L.labels i,
        ∀ x ∈ (DeleteCoordinate (CoordinateSlice C p a) p).columns,
          IsProfile L (ProfileDecrement k i) x := by
-- BODY
  sorry
