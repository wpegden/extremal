import Tablet.AffineRank
import Tablet.ExactProfileCount
import Tablet.FullProfileFamily
import Tablet.IsProfile
import Tablet.LabelFamily
import Tablet.LabelProduct
import Tablet.ProfileMultinomial
import Tablet.SupportRows

-- [TABLET NODE: FullProfileConstruction]
theorem FullProfileConstruction {F : Type} [Field F] [Fintype F]
    {s : Nat} (L : LabelFamily F s) (n : Nat) (k : Fin s → Nat) :
    (FullProfileFamily L n k).columns.card =
        ProfileMultinomial n k * LabelProduct L k ∧
      ((0 < n ∧ ∀ i, (L.labels i).card = 1) →
        AffineRank (FullProfileFamily L n k) ≤ n) ∧
      ((s = 1 ∧ ∃ i, 1 < (L.labels i).card) →
        AffineRank (FullProfileFamily L n k) ≤ n + 1) ∧
      ((0 < ∑ i, k i ∧ ∑ i, k i ≤ n) →
        (SupportRows (FullProfileFamily L n k)).card = n) := by
-- BODY
  sorry
