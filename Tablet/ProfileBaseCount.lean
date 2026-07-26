import Tablet.LabelProduct
import Tablet.ProfileMultinomial

-- [TABLET NODE: ProfileBaseCount]
def ProfileBaseCount {F : Type} [Zero F] {s : Nat}
    (L : LabelFamily F s) (n : Nat) (k : Fin s → Nat) : Nat :=
-- BODY
  ProfileMultinomial n k * LabelProduct L k
