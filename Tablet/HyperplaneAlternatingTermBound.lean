import Tablet.HyperplaneAltTerm

-- [TABLET NODE: HyperplaneAlternatingTermBound]
theorem HyperplaneAlternatingTermBound
    (q r k i : Nat) (hq : 2 ≤ q) (hi2 : 2 ≤ i) (hir : i ≤ r)
    (hlarge : 2 * (q - 1) * k ≤ r) :
    ∀ s, s ≤ k →
      HyperplaneAltTerm q r k i s ≤
        r.choose k * (q - 1) ^ (i - 2) := by
-- BODY
  sorry
