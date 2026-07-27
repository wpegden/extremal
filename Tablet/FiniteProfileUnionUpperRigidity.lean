import Tablet.ExactProfileCardinalityLe
import Tablet.ExactProfileSaturation
import Tablet.FiniteProfileThreshold
import Tablet.FinsetSummandEquality
import Tablet.IsShiftedProfile
import Tablet.LabelProduct
import Tablet.LinearRank
import Tablet.ProfilePartPartition
import Tablet.SupportRows
import Tablet.ZeroProfileIff

-- [TABLET NODE: FiniteProfileUnionUpperRigidity]
theorem FiniteProfileUnionUpperRigidity
    {s : Nat} (S : Finset (Fin s → Nat)) (hS : S.Nonempty)
    (labelCard : Fin s → Nat)
    (hlabelCard : ∀ i, 0 < labelCard i)
    (hregime : s = 1 ∨ ∀ i, labelCard i = 1) :
    ∃ R : Nat, 1 ≤ R ∧
      ∀ (F : Type) [inst : Field F] (L : LabelFamily F s),
        (∀ i, (L.labels i).card = labelCard i) →
        ∀ r, R ≤ r →
          ((∀ k ∈ S.erase 0, IsShiftedProfile L k) →
            ProfileExtremal L r (↑S : Set (Fin s → Nat)) ≤
                ∑ k ∈ S, ProfileMultinomial (r + 1) k ∧
              ∀ C : VectorFamily F,
                LinearRank C ≤ r →
                (∀ x ∈ C.columns,
                  IsProfileUnion L (↑S : Set (Fin s → Nat)) x) →
                C.columns.card =
                    ∑ k ∈ S, ProfileMultinomial (r + 1) k →
                ∀ k ∈ S.erase 0,
                  (ProfilePart L k C).columns.card =
                      ProfileMultinomial (r + 1) k ∧
                    LinearRank (ProfilePart L k C) = r ∧
                    (SupportRows (ProfilePart L k C)).card = r + 1 ∧
                    ∀ h ∈ S.erase 0,
                      SupportRows (ProfilePart L h C) =
                        SupportRows (ProfilePart L k C)) ∧
          ((∀ k ∈ S.erase 0, ¬ IsShiftedProfile L k) →
            ProfileExtremal L r (↑S : Set (Fin s → Nat)) ≤
                ∑ k ∈ S,
                  ProfileMultinomial r k * LabelProduct L k ∧
              ∀ C : VectorFamily F,
                LinearRank C ≤ r →
                (∀ x ∈ C.columns,
                  IsProfileUnion L (↑S : Set (Fin s → Nat)) x) →
                C.columns.card =
                    ∑ k ∈ S,
                      ProfileMultinomial r k * LabelProduct L k →
                ∀ k ∈ S.erase 0,
                  (ProfilePart L k C).columns.card =
                      ProfileMultinomial r k * LabelProduct L k ∧
                    LinearRank (ProfilePart L k C) = r ∧
                    (SupportRows (ProfilePart L k C)).card = r ∧
                    ∀ h ∈ S.erase 0,
                      SupportRows (ProfilePart L h C) =
                        SupportRows (ProfilePart L k C)) := by
-- BODY
  sorry
