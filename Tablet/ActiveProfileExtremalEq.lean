import Tablet.ActiveProfileExactEquiv
import Tablet.ProfileExtremal

-- [TABLET NODE: ActiveProfileExtremalEq]
theorem ActiveProfileExtremalEq {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat) (r : Nat) :
    ProfileExtremal L r {h | h = k} =
      ProfileExtremal (ActiveLabelFamily L k) r
        {h | h = ActiveProfile k} := by
-- BODY
  sorry
