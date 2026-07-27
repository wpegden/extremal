import Tablet.ActiveLabelCard
import Tablet.ActiveProfileExtremalEq
import Tablet.ActiveProfileFormulaTransport
import Tablet.ActiveProfileProperties
import Tablet.ActiveProfileShiftedEquiv
import Tablet.SupportRows
import Tablet.TMain
import Mathlib.Tactic

-- [TABLET NODE: TMainNonzero]
theorem TMainNonzero {s : Nat} (k labelCard : Fin s → Nat)
    (htotal : 0 < ∑ i, k i)
    (hlabelCard : ∀ i, 0 < labelCard i)
    (hregime : s = 1 ∨ ∀ i, labelCard i = 1) :
    ∃ Q : Nat, 1 ≤ Q ∧
      ∀ (F : Type) [inst : Field F] (L : LabelFamily F s),
        (∀ i, (L.labels i).card = labelCard i) →
        ∀ r, Q ≤ r →
          (IsShiftedProfile L k →
            ProfileExtremal L r {h | h = k} =
                ProfileMultinomial (r + 1) k ∧
              ∀ C : VectorFamily F,
                LinearRank C ≤ r →
                (∀ x ∈ C.columns, IsProfile L k x) →
                C.columns.card =
                    ProfileExtremal L r {h | h = k} →
                (SupportRows C).card = r + 1) ∧
          (¬ IsShiftedProfile L k →
            ProfileExtremal L r {h | h = k} =
                ProfileMultinomial r k * LabelProduct L k ∧
              ∀ C : VectorFamily F,
                LinearRank C ≤ r →
                (∀ x ∈ C.columns, IsProfile L k x) →
                C.columns.card =
                    ProfileExtremal L r {h | h = k} →
                (SupportRows C).card = r) := by
-- BODY
  sorry
