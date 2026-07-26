import Tablet.Preamble

-- [TABLET NODE: ProfileDecrement]
def ProfileDecrement {s : Nat} (k : Fin s → Nat) (i : Fin s) :
    Fin s → Nat :=
-- BODY
  Function.update k i (k i - 1)
