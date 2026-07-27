import Tablet.WeightIdealEquality
import Tablet.WeightExtremal

-- [TABLET NODE: WeightZeroSpecialization]
theorem WeightZeroSpecialization
    (F : Type) [Field F] [Fintype F] (r : Nat) :
    WeightExtremal F r {i | i = 0} =
        WeightExtremal F r {i | i ≤ 0} ∧
      WeightExtremal F r {i | i = 0} = 1 := by
-- BODY
  sorry
