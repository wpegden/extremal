import Tablet.ActiveProfileReindex

-- [TABLET NODE: ActiveProfile]
noncomputable def ActiveProfile {s : Nat} (k : Fin s → Nat) :
    Fin (Fintype.card (ActiveProfileIndex k)) → Nat :=
-- BODY
  fun j => k (ActiveProfileReindex k j).1
