import Tablet.CoWeight
import Tablet.CoordinateRestriction
import Tablet.ExactCoWeightCount
import Tablet.FamilyRow
import Tablet.LinearRank

-- [TABLET NODE: CoWeightZeroProjectionSaturation]
theorem CoWeightZeroProjectionSaturation
    (F : Type) [Field F] [Fintype F] (r : Nat) (C : VectorFamily F)
    (hrank : LinearRank C = r)
    (hnonzero :
      ∀ (x : C.columns) (i : Fin C.rowCount), x.1 i ≠ 0)
    (hcard : C.columns.card = (Fintype.card F - 1) ^ r) :
    ∃ f : Fin r → Fin C.rowCount,
      Function.Injective f ∧
      LinearIndependent F (fun j => FamilyRow C (f j)) ∧
      (∀ i : Fin C.rowCount, ∃ coefficients : Fin r → F,
        FamilyRow C i =
          ∑ j : Fin r, coefficients j • FamilyRow C (f j)) ∧
      ∀ v : Fin r → F, (∀ j, v j ≠ 0) →
        ∃ x : C.columns, ∀ j, x.1 (f j) = v j := by
-- BODY
  sorry
