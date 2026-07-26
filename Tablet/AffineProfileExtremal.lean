import Tablet.AffineRank
import Tablet.AttainableCardinalities
import Tablet.IsProfileUnion
import Mathlib.Data.Nat.Lattice

-- [TABLET NODE: AffineProfileExtremal]
noncomputable def AffineProfileExtremal {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (r : Nat) (S : Set (Fin s → Nat)) : Nat :=
-- BODY
  sSup (AttainableCardinalities AffineRank
    (fun _ x => IsProfileUnion L S x) r)
