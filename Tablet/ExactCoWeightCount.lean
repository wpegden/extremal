import Tablet.CoWeight
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Basic

-- [TABLET NODE: ExactCoWeightCount]
theorem ExactCoWeightCount (F : Type) [Field F] [Fintype F]
    (n k : Nat) :
    Set.ncard {x : Fin n → F | CoWeight x = k} =
      n.choose k * (Fintype.card F - 1) ^ (n - k) := by
-- BODY
  sorry
