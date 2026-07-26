import Tablet.IsProfile
import Tablet.LabelFamily
import Tablet.LabelProduct
import Tablet.ProfileMultinomial
import Mathlib.Data.Set.Card

-- [TABLET NODE: ExactProfileCount]
theorem ExactProfileCount {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (n : Nat) (k : Fin s → Nat) :
    Set.ncard {x : Fin n → F | IsProfile L k x} =
      ProfileMultinomial n k * LabelProduct L k := by
-- BODY
  sorry
