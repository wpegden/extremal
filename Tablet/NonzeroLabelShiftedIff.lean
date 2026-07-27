import Tablet.IsShiftedProfile
import Tablet.NonzeroLabelFamily
import Tablet.NonzeroLabelSpecializationIdentities
import Mathlib.Tactic

-- [TABLET NODE: NonzeroLabelShiftedIff]
theorem NonzeroLabelShiftedIff
    (F : Type) [Field F] [Fintype F] (k : Nat) :
    IsShiftedProfile (NonzeroLabelFamily F) (fun _ => k) ↔
      Fintype.card F = 2 ∧ Even k := by
-- BODY
  sorry
