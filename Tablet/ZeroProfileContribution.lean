import Tablet.ExactProfileUnique
import Tablet.FullProfileFamily
import Tablet.FullProfileUnionFamily
import Tablet.ProfilePart
import Tablet.ZeroProfileIff

-- [TABLET NODE: ZeroProfileContribution]
theorem ZeroProfileContribution
    {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (n : Nat) (S : Finset (Fin s → Nat))
    (C : VectorFamily F) :
    (ProfilePart L (0 : Fin s → Nat) C).columns ⊆ {0} ∧
      (ProfilePart L (0 : Fin s → Nat) C).columns.card ≤ 1 ∧
      (FullProfileFamily L n (0 : Fin s → Nat)).columns = {0} ∧
      ((0 : Fin n → F) ∈ (FullProfileUnionFamily L n S).columns ↔
        (0 : Fin s → Nat) ∈ S) := by
-- BODY
  sorry
