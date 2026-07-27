import Tablet.CoWeightIdealEquality
import Tablet.CoWeightZeroProjectionSaturation
import Tablet.FamilyRow
import Tablet.LinearRank
import Tablet.SparseTorusFunctional

-- [TABLET NODE: CKZero]
theorem CKZero (F : Type) [Field F] [Fintype F] (r : Nat) :
    CoWeightExtremal F r {i | i = 0} =
        (Fintype.card F - 1) ^ r ∧
      ∀ C : VectorFamily F,
        (∀ (x : C.columns) (i : Fin C.rowCount), x.1 i ≠ 0) →
        LinearRank C = r →
        C.columns.card = (Fintype.card F - 1) ^ r →
        ∃ f : Fin r → Fin C.rowCount,
          Function.Injective f ∧
          LinearIndependent F (fun j => FamilyRow C (f j)) ∧
          ∀ i : Fin C.rowCount, ∃ j : Fin r, ∃ a : F,
            FamilyRow C i = a • FamilyRow C (f j) := by
-- BODY
  sorry
