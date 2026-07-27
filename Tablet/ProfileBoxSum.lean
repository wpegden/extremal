import Tablet.LabelProduct
import Mathlib.Data.Pi.Interval
import Tablet.ProfileMultinomial

-- [TABLET NODE: ProfileBoxSum]
def ProfileBoxSum {F : Type} [Zero F] {s : Nat}
    (L : LabelFamily F s) (r : Nat) (k : Fin s → Nat) : Nat :=
-- BODY
  ∑ k' ∈ Finset.Iic k, ProfileMultinomial r k' * LabelProduct L k'
