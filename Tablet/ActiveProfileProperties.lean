import Tablet.ActiveLabelCard
import Tablet.ActiveProfile
import Mathlib.Tactic

-- [TABLET NODE: ActiveProfileProperties]
theorem ActiveProfileProperties {s : Nat} (k labelCard : Fin s → Nat)
    (htotal : 0 < ∑ i, k i) (hlabelCard : ∀ i, 0 < labelCard i) :
    0 < Fintype.card (ActiveProfileIndex k) ∧
      (∀ j, 0 < ActiveProfile k j) ∧
      (∀ j, 0 < ActiveLabelCard labelCard k j) ∧
      (s = 1 →
        (∀ i, 0 < k i) ∧
          Fintype.card (ActiveProfileIndex k) = 1) ∧
      ((∀ i, labelCard i = 1) →
        ∀ j, ActiveLabelCard labelCard k j = 1) := by
-- BODY
  sorry
