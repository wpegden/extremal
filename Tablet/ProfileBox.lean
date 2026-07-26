import Tablet.Preamble
import Mathlib.Data.Fintype.Pi

-- [TABLET NODE: ProfileBox]
def ProfileBox {s : Nat} (k : Fin s → Nat) : Finset (Fin s → Nat) :=
-- BODY
  Fintype.piFinset fun i => Finset.range (k i + 1)
