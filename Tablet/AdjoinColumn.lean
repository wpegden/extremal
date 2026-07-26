import Tablet.VectorFamily

-- [TABLET NODE: AdjoinColumn]
noncomputable def AdjoinColumn {F : Type} {n : Nat}
    (C : Finset (Fin n → F)) (v : Fin n → F) : Finset (Fin n → F) := by
-- BODY
  classical
  exact insert v C
