import Tablet.IsProfileUnion
import Tablet.NonzeroProfileWeightEquivalence
import Tablet.ProfileExtremal
import Tablet.WeightExtremal

-- [TABLET NODE: NonzeroProfileExtremalEquality]
theorem NonzeroProfileExtremalEquality
    (F : Type) [Field F] [Fintype F] (r k : Nat) :
    ProfileExtremal (NonzeroLabelFamily F) r
        {h | h = fun _ => k} =
      WeightExtremal F r {i | i = k} := by
-- BODY
  sorry
