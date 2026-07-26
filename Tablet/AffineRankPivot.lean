import Tablet.AdjoinColumn
import Tablet.AffineRank

-- [TABLET NODE: AffineRankPivot]
theorem AffineRankPivot {F : Type} [Field F] {n : Nat}
    (C : Finset (Fin (n + 1) → F)) (p : Fin (n + 1))
    (a b : F) (v : Fin (n + 1) → F)
    (hconst : ∀ x ∈ C, x p = a) (hv : v p = b) (hab : a ≠ b) :
    AffineRank
        { rowCount := n + 1
          columns := AdjoinColumn C v } =
      AffineRank
          { rowCount := n + 1
            columns := C } + 1 := by
-- BODY
  sorry
