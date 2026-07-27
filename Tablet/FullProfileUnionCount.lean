import Tablet.ExactProfileCount
import Tablet.ExactProfileUnique
import Tablet.FullProfileFamily
import Tablet.FullProfileUnionFamily
import Tablet.IsProfileUnion
import Tablet.ZeroProfileContribution

-- [TABLET NODE: FullProfileUnionCount]
theorem FullProfileUnionCount
    {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (n : Nat) (S : Finset (Fin s → Nat)) :
    (∀ x, x ∈ (FullProfileUnionFamily L n S).columns ↔
      IsProfileUnion L (↑S : Set (Fin s → Nat)) x) ∧
      (FullProfileUnionFamily L n S).columns.card =
        ∑ k ∈ S, ProfileMultinomial n k * LabelProduct L k := by
-- BODY
  sorry
