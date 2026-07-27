import Tablet.LabelFamily
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

-- [TABLET NODE: IsShiftedProfile]
noncomputable def IsShiftedProfile {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat) : Prop := by
-- BODY
  classical
  exact ∃ ell : Fin s → F,
    (∀ i, L.labels i = {ell i}) ∧
      ∑ i, (k i : F) * ell i = 0
