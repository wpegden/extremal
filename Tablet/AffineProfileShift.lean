import Tablet.LabelFamily

-- [TABLET NODE: AffineProfileShift]
noncomputable def AffineProfileShift {F : Type} [Zero F] {s : Nat}
    (L : LabelFamily F s) : Nat := by
-- BODY
  classical
  exact if s = 1 ∧ ∃ i, 1 < (L.labels i).card then 1 else 0
