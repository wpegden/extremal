import Tablet.AffineRankSandwich
import Tablet.AffineProfileExtremal
import Tablet.AttainableCardinalities
import Tablet.ExactProfileCardinalityLe
import Tablet.ExactProfileExtremalSandwich
import Tablet.FullProfileConstruction
import Tablet.IsProfile
import Tablet.IsProfileUnion
import Tablet.IsShiftedProfile
import Tablet.LabelProduct
import Tablet.ProfileExtremal
import Tablet.ShiftedFullProfileRankBound
import Tablet.SupportRows
import Tablet.TEven

-- [TABLET NODE: OrdinaryShiftedSingletonCase]
theorem OrdinaryShiftedSingletonCase {s : Nat}
    (k labelCard : Fin s → Nat) (hs : 0 < s)
    (hk : ∀ i, 0 < k i) (hlabelCard : ∀ i, 0 < labelCard i) :
    ∃ Q : Nat, 1 ≤ Q ∧
      ∀ (F : Type) [inst : Field F] (L : LabelFamily F s),
        (∀ i, (L.labels i).card = labelCard i) →
        IsShiftedProfile L k →
        ∀ r, Q ≤ r →
          ProfileExtremal L r {h | h = k} =
              ProfileMultinomial (r + 1) k ∧
            ∀ C : VectorFamily F,
              LinearRank C ≤ r →
              (∀ x ∈ C.columns, IsProfile L k x) →
              C.columns.card =
                  ProfileExtremal L r {h | h = k} →
              (SupportRows C).card = r + 1 := by
-- BODY
  sorry
