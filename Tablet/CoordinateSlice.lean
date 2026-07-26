import Tablet.VectorFamily

-- [TABLET NODE: CoordinateSlice]
noncomputable def CoordinateSlice {F : Type} {n : Nat}
    (C : Finset (Fin (n + 1) → F)) (p : Fin (n + 1)) (a : F) :
    Finset (Fin (n + 1) → F) := by
-- BODY
  classical
  exact C.filter fun x => x p = a
