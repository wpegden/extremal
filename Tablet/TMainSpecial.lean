import Tablet.PositiveWeightSpecialization
import Tablet.WeightZeroSpecialization

-- [TABLET NODE: TMainSpecial]
theorem TMainSpecial (q k : Nat) (hq : 1 < q) :
    ∃ R : Nat, 1 ≤ R ∧
      ∀ (F : Type) [Field F] [Fintype F],
        Fintype.card F = q →
        ∀ r : Nat, R ≤ r →
          ((q = 2 ∧ Even k) →
            WeightExtremal F r {i | i = k} =
              (r + 1).choose k) ∧
          ((q ≠ 2 ∨ ¬ Even k) →
            WeightExtremal F r {i | i = k} =
              r.choose k * (q - 1) ^ k) := by
-- BODY
  sorry
