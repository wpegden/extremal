import Tablet.FullProfileFamily
import Tablet.LinearRank

-- [TABLET NODE: FullProfileLinearRankBound]
theorem FullProfileLinearRankBound {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (n : Nat) (k : Fin s → Nat) :
    LinearRank (FullProfileFamily L n k) ≤ n := by
-- BODY
  unfold LinearRank
  calc
    Module.finrank F
        (Submodule.span F
          ((FullProfileFamily L n k).columns :
            Set (Fin (FullProfileFamily L n k).rowCount → F))) ≤
        Module.finrank F
          (⊤ : Submodule F
            (Fin (FullProfileFamily L n k).rowCount → F)) :=
      Submodule.finrank_mono le_top
    _ = (FullProfileFamily L n k).rowCount := by simp
    _ = n := by rfl
