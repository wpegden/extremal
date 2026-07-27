import Tablet.LabelProduct
import Tablet.NonzeroLabelFamily
import Tablet.ProfileMultinomial

-- [TABLET NODE: NonzeroLabelSpecializationIdentities]
theorem NonzeroLabelSpecializationIdentities
    (F : Type) [Field F] [Fintype F] (n k : Nat) :
    ((NonzeroLabelFamily F).labels 0).card =
        Fintype.card F - 1 ∧
      ProfileMultinomial n (fun _ : Fin 1 => k) = n.choose k ∧
      LabelProduct (NonzeroLabelFamily F) (fun _ => k) =
        (Fintype.card F - 1) ^ k := by
-- BODY
  sorry
