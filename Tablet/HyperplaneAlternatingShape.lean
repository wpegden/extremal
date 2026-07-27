import Tablet.HyperplaneAltTerm

-- [TABLET NODE: HyperplaneAlternatingShape]
theorem HyperplaneAlternatingShape
    (q r k i : Nat) (hq : 2 ≤ q) (hi : i ≤ r) :
    (∀ a b c, a ≤ b → b ≤ c → c ≤ k →
        HyperplaneAltTerm q r k i a ≠ 0 →
        HyperplaneAltTerm q r k i c ≠ 0 →
        HyperplaneAltTerm q r k i b ≠ 0) ∧
      (∀ s, s < k →
        HyperplaneAltTerm q r k i s ≠ 0 →
        HyperplaneAltTerm q r k i (s + 1) ≠ 0 →
        HyperplaneAltTerm q r k i s *
            ((i - s) * (k - s) * (q - 1)) =
          HyperplaneAltTerm q r k i (s + 1) *
            ((s + 1) * ((r - i) - (k - s) + 1))) ∧
      ∃ t, t ≤ k ∧
        (∀ s, s < t →
          HyperplaneAltTerm q r k i s ≤
            HyperplaneAltTerm q r k i (s + 1)) ∧
        (∀ s, t ≤ s → s < k →
          HyperplaneAltTerm q r k i (s + 1) ≤
            HyperplaneAltTerm q r k i s) := by
-- BODY
  sorry
