import Tablet.FiniteProfileUnionUpperRigidity
import Tablet.FullProfileUnionCount
import Tablet.FullProfileUnionRankBounds
import Tablet.ProfilePartPartition
import Tablet.SupportRowsCharacterization
import Tablet.ZeroProfileIff

-- [TABLET NODE: CMultipleWeights]
theorem CMultipleWeights
    {s : Nat} (S : Finset (Fin s → Nat)) (hS : S.Nonempty)
    (labelCard : Fin s → Nat)
    (hlabelCard : ∀ i, 0 < labelCard i)
    (hregime : s = 1 ∨ ∀ i, labelCard i = 1) :
    ∃ R : Nat, 1 ≤ R ∧
      ∀ (F : Type) [inst : Field F] (L : LabelFamily F s),
        (∀ i, (L.labels i).card = labelCard i) →
        ((∀ k ∈ S.erase 0, IsShiftedProfile L k) ∨
          (∀ k ∈ S.erase 0, ¬ IsShiftedProfile L k)) →
        ∀ r, R ≤ r →
          (S.erase 0 = ∅ →
            ProfileExtremal L r (↑S : Set (Fin s → Nat)) = 1) ∧
          ((S.erase 0).Nonempty →
            (∀ k ∈ S.erase 0, IsShiftedProfile L k) →
            ProfileExtremal L r (↑S : Set (Fin s → Nat)) =
                ∑ k ∈ S, ProfileMultinomial (r + 1) k ∧
              ∀ C : VectorFamily F,
                LinearRank C ≤ r →
                (∀ x ∈ C.columns,
                  IsProfileUnion L (↑S : Set (Fin s → Nat)) x) →
                C.columns.card =
                    ProfileExtremal L r (↑S : Set (Fin s → Nat)) →
                (SupportRows C).card = r + 1) ∧
          ((S.erase 0).Nonempty →
            (∀ k ∈ S.erase 0, ¬ IsShiftedProfile L k) →
            ProfileExtremal L r (↑S : Set (Fin s → Nat)) =
                ∑ k ∈ S,
                  ProfileMultinomial r k * LabelProduct L k ∧
              ∀ C : VectorFamily F,
                LinearRank C ≤ r →
                (∀ x ∈ C.columns,
                  IsProfileUnion L (↑S : Set (Fin s → Nat)) x) →
                C.columns.card =
                    ProfileExtremal L r (↑S : Set (Fin s → Nat)) →
                (SupportRows C).card = r) := by
-- BODY
  sorry
