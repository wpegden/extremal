import Tablet.LabelFamily
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

-- [TABLET NODE: LabelProduct]
def LabelProduct {F : Type} [Zero F] {s : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat) : Nat :=
-- BODY
  ∏ i, (L.labels i).card ^ k i
