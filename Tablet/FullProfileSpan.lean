import Tablet.CoordinateSumZero
import Tablet.FullProfileFamily
import Tablet.IsProfile
import Tablet.IsShiftedProfile
import Tablet.LabelFamily
import Tablet.LinearRank

-- [TABLET NODE: FullProfileSpan]
theorem FullProfileSpan
    {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (n : Nat) (k : Fin s → Nat)
    (htotal : 0 < ∑ i, k i) (hfit : ∑ i, k i < n)
    (hregime : s = 1 ∨ ∀ i, (L.labels i).card = 1) :
    CoordinateSumZero F (FullProfileFamily L n k).rowCount ≤
        Submodule.span F
          ((FullProfileFamily L n k).columns :
            Set (Fin (FullProfileFamily L n k).rowCount → F)) ∧
      (IsShiftedProfile L k →
        Submodule.span F
            ((FullProfileFamily L n k).columns :
              Set (Fin (FullProfileFamily L n k).rowCount → F)) =
              CoordinateSumZero F
                (FullProfileFamily L n k).rowCount ∧
          LinearRank (FullProfileFamily L n k) = n - 1) ∧
      (¬ IsShiftedProfile L k →
        Submodule.span F
            ((FullProfileFamily L n k).columns :
              Set (Fin (FullProfileFamily L n k).rowCount → F)) =
              ⊤ ∧
          LinearRank (FullProfileFamily L n k) = n) := by
-- BODY
  sorry
