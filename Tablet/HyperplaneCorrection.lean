import Tablet.Preamble

-- [TABLET NODE: HyperplaneCorrection]
def HyperplaneCorrection (q r k i : Nat) : Int :=
-- BODY
  ∑ s ∈ Finset.range (k + 1),
    if i ≤ r ∧ i + k ≤ r + 1 + s then
      (-1 : Int) ^ (i + s) *
        ((q : Int) - 1) ^ (r + 1 + s - i - k) *
        (i.choose s : Int) * ((r - i).choose (k - s) : Int)
    else 0
