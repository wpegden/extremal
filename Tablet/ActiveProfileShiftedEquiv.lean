import Tablet.ActiveLabelFamily
import Tablet.ActiveProfile
import Tablet.ActiveProfileProperties
import Tablet.IsShiftedProfile
import Mathlib.Tactic

-- [TABLET NODE: ActiveProfileShiftedEquiv]
theorem ActiveProfileShiftedEquiv {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat)
    (htotal : 0 < ∑ i, k i)
    (hregime : s = 1 ∨ ∀ i, (L.labels i).card = 1) :
    IsShiftedProfile L k ↔
      IsShiftedProfile (ActiveLabelFamily L k) (ActiveProfile k) := by
-- BODY
  sorry
