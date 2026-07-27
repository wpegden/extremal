import Tablet.ActiveProfileExactEquiv
import Tablet.ExactProfileCount
import Tablet.IsShiftedProfile

-- [TABLET NODE: ActiveProfileFormulaTransport]
theorem ActiveProfileFormulaTransport {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat) (n : Nat) :
    ProfileMultinomial n (ActiveProfile k) *
          LabelProduct (ActiveLabelFamily L k) (ActiveProfile k) =
        ProfileMultinomial n k * LabelProduct L k ∧
      (IsShiftedProfile L k →
        ProfileMultinomial n (ActiveProfile k) =
          ProfileMultinomial n k) := by
-- BODY
  sorry
