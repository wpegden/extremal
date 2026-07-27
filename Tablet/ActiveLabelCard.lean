import Tablet.ActiveProfileReindex

-- [TABLET NODE: ActiveLabelCard]
noncomputable def ActiveLabelCard {s : Nat} (labelCard k : Fin s → Nat) :
    Fin (Fintype.card (ActiveProfileIndex k)) → Nat :=
-- BODY
  fun j => labelCard (ActiveProfileReindex k j).1
