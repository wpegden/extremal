import Tablet.LabelProduct
import Tablet.ProfileMultinomial
import Tablet.TruncatedProfiles

-- [TABLET NODE: ProfileCountSum]
noncomputable def ProfileCountSum {F : Type} [Zero F] {s : Nat}
    (L : LabelFamily F s) (r : Nat) (S : Set (Fin s → Nat)) : Nat := by
-- BODY
  classical
  exact ∑ k ∈ TruncatedProfiles s r,
    if k ∈ S then ProfileMultinomial r k * LabelProduct L k else 0
