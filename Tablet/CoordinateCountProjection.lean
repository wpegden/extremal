import Tablet.CoWeight
import Tablet.Weight

-- [TABLET NODE: CoordinateCountProjection]
theorem CoordinateCountProjection {F : Type} [Field F] {n t : Nat}
    (f : Fin t → Fin n) (hf : Function.Injective f) (x : Fin n → F) :
    Weight (fun j => x (f j)) ≤ Weight x ∧
      CoWeight (fun j => x (f j)) ≤ CoWeight x := by
-- BODY
  sorry
