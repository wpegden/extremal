import Tablet.Preamble
import Mathlib.Data.Set.Card

-- [TABLET NODE: NonzeroDotProductCount]
theorem NonzeroDotProductCount
    (F : Type) [Field F] [Fintype F] (n : Nat)
    (u : Fin n → F) (hu : ∀ j, u j ≠ 0) (β : F) :
    (β = 0 →
      (Fintype.card F : Int) *
          (Set.ncard {x : Fin n → F |
            (∀ j, x j ≠ 0) ∧ ∑ j, u j * x j = β} : Int) =
        ((Fintype.card F : Int) - 1) ^ n +
          (-1 : Int) ^ n * ((Fintype.card F : Int) - 1)) ∧
      (β ≠ 0 →
        (Fintype.card F : Int) *
            (Set.ncard {x : Fin n → F |
              (∀ j, x j ≠ 0) ∧ ∑ j, u j * x j = β} : Int) =
          ((Fintype.card F : Int) - 1) ^ n +
            (-1 : Int) ^ (n + 1)) := by
-- BODY
  sorry
