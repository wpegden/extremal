import Tablet.CoWeight
import Tablet.IsProfile
import Tablet.IsProfileUnion
import Tablet.LabelFamily
import Tablet.Weight
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Basic

-- [TABLET NODE: LengthMonotonicity]
theorem LengthMonotonicity
    {F : Type} [Field F] {s : Nat} (L : LabelFamily F s)
    (S : Set (Fin s → Nat)) (n : Nat)
    (K : Type) [Field K] [Fintype K] (k : Nat) :
    Set.ncard {x : Fin n → F | IsProfileUnion L S x} ≤
        Set.ncard {x : Fin (n + 1) → F | IsProfileUnion L S x} ∧
      Set.ncard {x : Fin n → K | Weight x ≤ k} ≤
        Set.ncard {x : Fin (n + 1) → K | Weight x ≤ k} ∧
      Set.ncard {x : Fin n → K | CoWeight x ≤ k} ≤
        Set.ncard {x : Fin (n + 1) → K | CoWeight x ≤ k} := by
-- BODY
  sorry
