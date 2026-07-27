import Tablet.AffineProfileDefectMonotone
import Tablet.AffineProfileStrictEquality
import Tablet.AffineProfileExtremal
import Tablet.AffineProfileShift
import Tablet.AffineRank
import Tablet.AffineRankPivot
import Tablet.AffineRankSandwich
import Tablet.CIdealBound
import Tablet.EventuallyZeroOfStrictDescent
import Tablet.FullProfileConstruction
import Tablet.IsProfile
import Tablet.IsProfileUnion
import Tablet.LabelFamily
import Tablet.LabelProduct
import Tablet.ProfileBaseCount
import Tablet.ProfileCountPascal
import Tablet.ProfileDecrement
import Tablet.ProfileMultinomial
import Tablet.ShiftedAffineSliceRecurrence
import Tablet.SupportRows

-- [TABLET NODE: TEven]
theorem TEven {s : Nat} (k labelCard : Fin s → Nat) (hs : 0 < s)
    (hlabelCard : ∀ i, 0 < labelCard i) :
    ∃ Q : Nat, 1 ≤ Q ∧
      ∀ (F : Type) [inst : Field F] (L : LabelFamily F s),
        (∀ i, (L.labels i).card = labelCard i) →
        (s = 1 ∨ ∀ i, labelCard i = 1) →
        ∀ r, Q ≤ r →
          ((∀ i, k i = 0) →
            AffineProfileExtremal L r {k' | k' = k} = 1) ∧
          ((s = 1 ∧ ∃ i, 1 < labelCard i) →
            AffineProfileExtremal L r {k' | k' = k} =
                ProfileMultinomial (r - 1) k * LabelProduct L k ∧
              ∀ C : VectorFamily F,
                AffineRank C ≤ r →
                (∀ x ∈ C.columns, IsProfile L k x) →
                C.columns.card =
                    AffineProfileExtremal L r {k' | k' = k} →
                0 < ∑ i, k i →
                (SupportRows C).card = r - 1) ∧
          ((∀ i, labelCard i = 1) →
            AffineProfileExtremal L r {k' | k' = k} =
                ProfileMultinomial r k ∧
              ∀ C : VectorFamily F,
                AffineRank C ≤ r →
                (∀ x ∈ C.columns, IsProfile L k x) →
                C.columns.card =
                    AffineProfileExtremal L r {k' | k' = k} →
                0 < ∑ i, k i →
                (SupportRows C).card = r) := by
-- BODY
  sorry
