import Tablet.Preamble
import Mathlib.Data.Fintype.Pi

-- [TABLET NODE: TruncatedProfiles]
def TruncatedProfiles (s r : Nat) : Finset (Fin s → Nat) :=
-- BODY
  (Fintype.piFinset fun _ : Fin s => Finset.range (r + 1)).filter fun k =>
    ∑ i, k i ≤ r
