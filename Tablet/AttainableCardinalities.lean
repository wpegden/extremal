import Tablet.VectorFamily
import Mathlib.Data.Set.Defs

-- [TABLET NODE: AttainableCardinalities]
def AttainableCardinalities {F : Type}
    (rankMeasure : VectorFamily F → Nat)
    (P : ∀ n, (Fin n → F) → Prop) (r : Nat) : Set Nat :=
-- BODY
  {m | ∃ C : VectorFamily F,
    rankMeasure C ≤ r ∧ (∀ x ∈ C.columns, P C.rowCount x) ∧ C.columns.card = m}
