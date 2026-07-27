import Tablet.FullProfileConstruction
import Tablet.FullProfileSpan
import Tablet.IsProfile
import Tablet.LabelProduct
import Tablet.ProfileMultinomial
import Tablet.SupportRestriction
import Tablet.SupportRowsCharacterization

-- [TABLET NODE: ExactProfileSaturation]
theorem ExactProfileSaturation
    {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat) (C : VectorFamily F)
    (hprofile : ∀ x ∈ C.columns, IsProfile L k x)
    (htotal : 0 < ∑ i, k i)
    (hfit : ∑ i, k i < (SupportRows C).card)
    (hcard :
      C.columns.card =
        ProfileMultinomial (SupportRows C).card k * LabelProduct L k)
    (hregime : s = 1 ∨ ∀ i, (L.labels i).card = 1) :
    (SupportRestriction C).columns =
        (FullProfileFamily L (SupportRows C).card k).columns ∧
      LinearRank C = LinearRank (SupportRestriction C) ∧
      (IsShiftedProfile L k →
        LinearRank C = (SupportRows C).card - 1) ∧
      (¬ IsShiftedProfile L k →
        LinearRank C = (SupportRows C).card) := by
-- BODY
  sorry
