import Tablet.ExactHyperplaneCoWeightCount
import Tablet.CoWeightLayerSize
import Tablet.HyperplaneAlternatingShape
import Tablet.HyperplaneAlternatingTermBound
import Tablet.UnimodalAlternatingSumBound

-- [TABLET NODE: HyperplaneCoWeightLowerBound]
theorem HyperplaneCoWeightLowerBound
    (F : Type) [Field F] [Fintype F] (r k : Nat) (hk : k ≤ r)
    (v : Fin r → F)
    (hv : 2 ≤ Set.ncard {j : Fin r | v j ≠ 0})
    (hlarge : 2 * (Fintype.card F - 1) * k ≤ r) :
    Fintype.card F * (Fintype.card F - 1) *
        Set.ncard {x : Fin r → F |
          CoWeight x = k ∧ ∑ j, v j * x j = 0} ≥
      (Fintype.card F - 2) *
        CoWeightLayerSize (Fintype.card F) r k := by
-- BODY
  sorry
