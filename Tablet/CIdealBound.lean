import Tablet.CoWeightExtremal
import Tablet.CoWeightIdealEquality
import Tablet.DownSetProfileEquality
import Tablet.IsProfileUnion
import Tablet.ProfileBoxSum
import Tablet.ProfileCountSum
import Tablet.ProfileExtremal
import Tablet.ProfileMultinomial
import Tablet.WeightExtremal
import Tablet.WeightIdealEquality

-- [TABLET NODE: CIdealBound]
theorem CIdealBound
    (K : Type) [Field K] [Fintype K]
    {F : Type} [Field F] {s : Nat} (hs : 0 < s)
    (L : LabelFamily F s) (r k : Nat) (profile : Fin s → Nat) :
    CoWeightExtremal K r {i | i = k} ≤
        ∑ i ∈ Finset.range (k + 1),
          r.choose i * (Fintype.card K - 1) ^ (r - i) ∧
      ProfileExtremal L r {k' | k' = profile} ≤
        ProfileBoxSum L r profile ∧
      WeightExtremal K r {i | i = k} ≤
        ∑ i ∈ Finset.range (k + 1),
          r.choose i * (Fintype.card K - 1) ^ i := by
-- BODY
  sorry
