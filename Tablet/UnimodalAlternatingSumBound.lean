import Tablet.Preamble

-- [TABLET NODE: UnimodalAlternatingSumBound]
theorem UnimodalAlternatingSumBound
    (a : Nat → Nat) (k t : Nat) (ht : t ≤ k)
    (hleft : ∀ s, s < t → a s ≤ a (s + 1))
    (hright : ∀ s, t ≤ s → s < k → a (s + 1) ≤ a s) :
    Int.natAbs
        (∑ s ∈ Finset.range (k + 1), (-1 : Int) ^ s * (a s : Int)) ≤
      a t := by
-- BODY
  sorry
