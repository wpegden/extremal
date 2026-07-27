import Tablet.AttainableCardinalities
import Tablet.CoWeight
import Tablet.LinearRank
import Mathlib.Data.Nat.Lattice

-- [TABLET NODE: CoWeightExtremal]
noncomputable def CoWeightExtremal (F : Type) [Field F] [Fintype F]
    (r : Nat) (T : Set Nat) : Nat :=
-- BODY
  sSup (AttainableCardinalities (LinearRank (F := F))
    (fun _ x => CoWeight (F := F) x ∈ T) r)
