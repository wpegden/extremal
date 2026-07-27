import Tablet.ActiveLabelFamily
import Tablet.ActiveProfile
import Tablet.IsProfile
import Mathlib.Tactic

-- [TABLET NODE: ActiveProfileExactEquiv]
theorem ActiveProfileExactEquiv {F : Type} [Zero F] {s n : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat) (x : Fin n → F) :
    IsProfile L k x ↔
      IsProfile (ActiveLabelFamily L k) (ActiveProfile k) x := by
-- BODY
  sorry
