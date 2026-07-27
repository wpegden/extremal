import Tablet.AttainableCardinalities
import Tablet.IsProfileUnion
import Tablet.NonzeroLabelFamily
import Tablet.NonzeroLabelShiftedIff
import Tablet.NonzeroLabelSpecializationIdentities
import Tablet.NonzeroProfileWeightEquivalence
import Tablet.ProfileExtremal
import Tablet.TMain
import Tablet.WeightExtremal

-- [TABLET NODE: PositiveWeightSpecialization]
theorem PositiveWeightSpecialization
    (q k : Nat) (hq : 1 < q) (hk : 0 < k) :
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
