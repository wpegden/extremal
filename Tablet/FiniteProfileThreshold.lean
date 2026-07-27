import Tablet.TMainNonzero

-- [TABLET NODE: FiniteProfileThreshold]
theorem FiniteProfileThreshold
    {s : Nat} (S : Finset (Fin s → Nat))
    (labelCard : Fin s → Nat)
    (hlabelCard : ∀ i, 0 < labelCard i)
    (hregime : s = 1 ∨ ∀ i, labelCard i = 1) :
    ∃ R : Nat, 1 ≤ R ∧
      (∀ k ∈ S, (∑ i, k i) + 2 ≤ R) ∧
      ∀ (F : Type) [inst : Field F] (L : LabelFamily F s),
        (∀ i, (L.labels i).card = labelCard i) →
        ∀ r, R ≤ r →
          ∀ k ∈ S.erase 0,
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
