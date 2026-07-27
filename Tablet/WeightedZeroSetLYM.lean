import Tablet.Preamble
import Mathlib.Data.Set.Card

-- [TABLET NODE: WeightedZeroSetLYM]
theorem WeightedZeroSetLYM
    (F : Type) [Field F] [Fintype F] (r : Nat)
    (B : Finset (Fin r → F))
    (hanti : ∀ x ∈ B, ∀ y ∈ B,
      ({j : Fin r | x j = 0} : Set (Fin r)) ⊂
          {j : Fin r | y j = 0} →
        False) :
    (∑ i ∈ Finset.range (r + 1),
        ((B.filter fun x => (Function.support x).ncard = i).card : Rat) /
          ((r.choose i * (Fintype.card F - 1) ^ i : Nat) : Rat)) ≤
      1 := by
-- BODY
  sorry
