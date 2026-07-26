import Tablet.IsProfile
import Tablet.VectorFamily

-- [TABLET NODE: FullProfileFamily]
noncomputable def FullProfileFamily {F : Type} [Field F] [Fintype F]
    {s : Nat} (L : LabelFamily F s) (n : Nat) (k : Fin s → Nat) :
    VectorFamily F := by
-- BODY
  classical
  exact
    { rowCount := n
      columns := Finset.univ.filter fun x => IsProfile L k x }
