import Tablet.Preamble

-- [TABLET NODE: CoWeightLayerSize]
def CoWeightLayerSize (q r k : Nat) : Nat :=
-- BODY
  r.choose k * (q - 1) ^ (r - k)
