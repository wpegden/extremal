import Tablet.IsProfile
import Tablet.VectorFamily
import Mathlib.Data.Fintype.Pi

-- [TABLET NODE: FullProfileFamily]
noncomputable def FullProfileFamily {F : Type} [Zero F]
    {s : Nat} (L : LabelFamily F s) (n : Nat) (k : Fin s → Nat) :
    VectorFamily F := by
-- BODY
  classical
  let alphabet : Finset F :=
    insert 0 (Finset.univ.biUnion fun i => L.labels i)
  exact
    { rowCount := n
      columns :=
        (Fintype.piFinset fun _ : Fin n => alphabet).filter fun x =>
          IsProfile L k x }
