import Tablet.AttainableCardinalities
import Tablet.LinearRank
import Tablet.Weight
import Mathlib.Data.Nat.Lattice

-- [TABLET NODE: WeightExtremal]
noncomputable def WeightExtremal (F : Type) [Field F]
    (r : Nat) (T : Set Nat) : Nat :=
-- BODY
  sSup (AttainableCardinalities (LinearRank (F := F))
    (fun _ x => Weight (F := F) x ∈ T) r)
