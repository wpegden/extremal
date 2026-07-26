import Tablet.AttainableCardinalities
import Tablet.IsProfileUnion
import Tablet.LinearRank
import Mathlib.Data.Nat.Lattice

-- [TABLET NODE: ProfileExtremal]
noncomputable def ProfileExtremal {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (r : Nat) (S : Set (Fin s → Nat)) : Nat :=
-- BODY
  sSup (AttainableCardinalities LinearRank
    (fun _ x => IsProfileUnion L S x) r)
