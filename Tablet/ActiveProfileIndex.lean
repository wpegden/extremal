import Tablet.Preamble

-- [TABLET NODE: ActiveProfileIndex]
abbrev ActiveProfileIndex {s : Nat} (k : Fin s → Nat) :=
-- BODY
  {i : Fin s // 0 < k i}
