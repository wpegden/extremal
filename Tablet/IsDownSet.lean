import Tablet.Preamble
import Mathlib.Data.Set.Defs

-- [TABLET NODE: IsDownSet]
def IsDownSet {s : Nat} (S : Set (Fin s → Nat)) : Prop :=
-- BODY
  ∀ ⦃k⦄, k ∈ S → ∀ ⦃k'⦄, (∀ i, k' i ≤ k i) → k' ∈ S
