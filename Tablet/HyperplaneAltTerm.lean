import Tablet.Preamble

-- [TABLET NODE: HyperplaneAltTerm]
def HyperplaneAltTerm (q r k i s : Nat) : Nat :=
-- BODY
  i.choose s * (r - i).choose (k - s) * (q - 1) ^ s
