import Tablet.ExactProfileUnique
import Tablet.IsProfileUnion
import Tablet.LinearRank
import Tablet.ProfilePart

-- [TABLET NODE: ProfilePartPartition]
theorem ProfilePartPartition
    {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (S : Finset (Fin s → Nat))
    (C : VectorFamily F)
    (hadmissible :
      ∀ x ∈ C.columns, IsProfileUnion L (↑S : Set (Fin s → Nat)) x) :
    (∀ k ∈ S,
        (ProfilePart L k C).rowCount = C.rowCount ∧
          ∀ x, x ∈ (ProfilePart L k C).columns ↔
            x ∈ C.columns ∧ IsProfile L k x) ∧
      (∀ k ∈ S,
        LinearRank (ProfilePart L k C) ≤ LinearRank C) ∧
      (∀ k ∈ S, ∀ h ∈ S, k ≠ h →
        Disjoint (ProfilePart L k C).columns
          (ProfilePart L h C).columns) ∧
      (∀ x, x ∈ C.columns ↔
        ∃ k ∈ S, x ∈ (ProfilePart L k C).columns) ∧
      C.columns.card =
        ∑ k ∈ S, (ProfilePart L k C).columns.card := by
-- BODY
  sorry
