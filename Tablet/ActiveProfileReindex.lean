import Tablet.ActiveProfileIndex

-- [TABLET NODE: ActiveProfileReindex]
noncomputable def ActiveProfileReindex {s : Nat} (k : Fin s → Nat) :
    Fin (Fintype.card (ActiveProfileIndex k)) ≃ ActiveProfileIndex k :=
-- BODY
  (Fintype.equivFin (ActiveProfileIndex k)).symm
