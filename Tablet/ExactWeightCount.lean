import Tablet.Preamble
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Basic

-- [TABLET NODE: ExactWeightCount]
theorem ExactWeightCount (F : Type) [Field F] [Fintype F]
    (n k : Nat) :
    Set.ncard {x : Fin n → F | (Function.support x).ncard = k} =
      n.choose k * (Fintype.card F - 1) ^ k := by
-- BODY
  sorry
