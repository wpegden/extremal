import Tablet.AttainableCardinalities
import Tablet.LinearRank
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Set.Card

-- [TABLET NODE: WeightExtremal]
noncomputable def WeightExtremal (F : Type) [Field F] [Fintype F]
    (r : Nat) (T : Set Nat) : Nat :=
-- BODY
  sSup (AttainableCardinalities (LinearRank (F := F))
    (fun _ x => (Function.support x).ncard ∈ T) r)
