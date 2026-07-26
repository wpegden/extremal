import Tablet.CoWeightLayerSize

-- [TABLET NODE: CoWeightLayerEstimates]
theorem CoWeightLayerEstimates
    (q r k : Nat) (hq : 3 ≤ q) (hk : 1 ≤ k)
    (hlarge : 3 * q ^ 2 * k ≤ r) :
    (∑ j ∈ Finset.range (k + 1),
        CoWeightLayerSize q (r - 1) j) <
        CoWeightLayerSize q r k ∧
      (∀ j, j < k →
        CoWeightLayerSize q r j <
          CoWeightLayerSize q r (j + 1)) ∧
      (∀ κ, κ ≤ k →
        CoWeightLayerSize q r κ ≤ CoWeightLayerSize q r k) ∧
      (∀ κ, κ ≤ k →
        (∑ j ∈ Finset.range κ, CoWeightLayerSize q r j) ≤
          if κ = 0 then 0
          else 2 * CoWeightLayerSize q r (κ - 1)) ∧
      (∀ κ, 1 ≤ κ → κ ≤ k →
        q * (q - 1) *
            (2 * CoWeightLayerSize q r (κ - 1)) <
          (q - 2) * CoWeightLayerSize q r κ) := by
-- BODY
  sorry
