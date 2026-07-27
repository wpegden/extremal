import Tablet.FullProfileFamily

-- [TABLET NODE: FullProfileUnionFamily]
noncomputable def FullProfileUnionFamily
    {F : Type} [Zero F] {s : Nat}
    (L : LabelFamily F s) (n : Nat) (S : Finset (Fin s → Nat)) :
    VectorFamily F := by
-- BODY
  classical
  exact
    { rowCount := n
      columns :=
        S.biUnion fun k => (FullProfileFamily L n k).columns }
