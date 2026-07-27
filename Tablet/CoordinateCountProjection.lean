import Tablet.CoWeight
import Mathlib.Data.Set.Card

-- [TABLET NODE: CoordinateCountProjection]
theorem CoordinateCountProjection {F : Type} [Field F] {n t : Nat}
    (f : Fin t → Fin n) (hf : Function.Injective f) (x : Fin n → F) :
    (Function.support (fun j => x (f j))).ncard ≤
        (Function.support x).ncard ∧
      CoWeight (fun j => x (f j)) ≤ CoWeight x := by
-- BODY
  sorry
