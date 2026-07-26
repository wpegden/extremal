import Tablet.CoWeight
import Tablet.CoWeightLayerSize
import Tablet.HyperplaneCorrection
import Tablet.NonzeroDotProductCount
import Mathlib.Data.Set.Card

-- [TABLET NODE: ExactHyperplaneCoWeightCount]
theorem ExactHyperplaneCoWeightCount
    (F : Type) [Field F] [Fintype F] (r k : Nat) (hk : k ≤ r)
    (v : Fin r → F) :
    let i := Set.ncard {j : Fin r | v j ≠ 0}
    (Fintype.card F : Int) *
        (Set.ncard {x : Fin r → F |
          CoWeight x = k ∧ ∑ j, v j * x j = 0} : Int) =
      (CoWeightLayerSize (Fintype.card F) r k : Int) +
        HyperplaneCorrection (Fintype.card F) r k i := by
-- BODY
  sorry
