import Tablet.AffineRank
import Tablet.AffineRankSandwich
import Tablet.IsProfile
import Tablet.LabelFamily
import Tablet.LinearRank

-- [TABLET NODE: SingletonProfileRankEquality]
theorem SingletonProfileRankEquality {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat) (ell : Fin s → F)
    (C : VectorFamily F)
    (hlabels : ∀ i, L.labels i = {ell i})
    (hweight : ∑ i, (k i : F) * ell i ≠ 0)
    (hprofile : ∀ x ∈ C.columns, IsProfile L k x) :
    AffineRank C = LinearRank C := by
-- BODY
  sorry
