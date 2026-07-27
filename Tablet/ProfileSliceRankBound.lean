import Tablet.AffineRank
import Tablet.AffineRankPivot
import Tablet.CoordinateSlice
import Tablet.FixedCoordinateSliceDeletion

-- [TABLET NODE: ProfileSliceRankBound]
theorem ProfileSliceRankBound {F : Type} [Field F] {n : Nat}
    (C : Finset (Fin (n + 1) → F)) (p : Fin (n + 1)) (a b : F)
    (hab : a ≠ b) (hb : (CoordinateSlice C p b).Nonempty) :
    AffineRank (DeleteCoordinate (CoordinateSlice C p a) p) + 1 ≤
      AffineRank
        { rowCount := n + 1
          columns := C } := by
-- BODY
  classical
  -- Choose v ∈ C_{p=b}, which is possible by the nonemptiness hypothesis
  obtain ⟨v, hv_mem⟩ := hb
  have hv_coord : v ∈ C := (Finset.mem_filter.mp hv_mem).1
  have hv_p : v p = b := (Finset.mem_filter.mp hv_mem).2
  -- Apply AffineRankPivot to relate the rank of the slice plus v to the rank of the slice
  have h_pivot := AffineRankPivot (CoordinateSlice C p a) p a b v
    (by
      intro x hx
      exact (Finset.mem_filter.mp hx).2)
    hv_p hab
  -- h_pivot: AffineRank {rowCount := n+1, columns := insert v (CoordinateSlice C p a)} =
  --          AffineRank {rowCount := n+1, columns := CoordinateSlice C p a} + 1
  -- Use FixedCoordinateSliceDeletion to relate the deleted coordinate rank to the slice rank
  have h_fixed := FixedCoordinateSliceDeletion C p a
  rcases h_fixed with ⟨_, h_rank_eq⟩
  -- h_rank_eq: AffineRank (DeleteCoordinate (CoordinateSlice C p a) p) =
  --            AffineRank {rowCount := n+1, columns := CoordinateSlice C p a}
  -- Monotonicity: AffineRank is monotone in the column set (with fixed rowCount)
  have h_affine_mono {m : Nat} {A B : Finset (Fin m → F)} (h : A ⊆ B) :
      AffineRank {rowCount := m, columns := A} ≤ AffineRank {rowCount := m, columns := B} := by
    dsimp [AffineRank]
    refine Submodule.finrank_mono ?_
    refine Submodule.span_mono ?_
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x, h hx, rfl⟩
  -- The slice and the adjoined vector are both subsets of C
  have h_slice_subset : CoordinateSlice C p a ⊆ C := by
    intro x hx
    exact (Finset.mem_filter.mp hx).1
  have h_insert_subset : insert v (CoordinateSlice C p a) ⊆ C := by
    intro x hx
    rcases Finset.mem_insert.mp hx with (rfl | hx')
    · exact hv_coord
    · exact h_slice_subset hx'
  have h_rank_le : AffineRank {rowCount := n + 1, columns := insert v (CoordinateSlice C p a)} ≤
                   AffineRank {rowCount := n + 1, columns := C} :=
    h_affine_mono h_insert_subset
  -- Combine the equalities and inequality
  -- Target: AffineRank (DeleteCoordinate (CoordinateSlice C p a) p) + 1 ≤ AffineRank {rowCount := n+1, columns := C}
  -- Using h_rank_eq, we can replace the LHS with AffineRank {rowCount := n+1, columns := CoordinateSlice C p a} + 1
  rw [h_rank_eq]
  -- Now target: AffineRank {rowCount := n+1, columns := CoordinateSlice C p a} + 1 ≤ AffineRank {rowCount := n+1, columns := C}
  -- From h_pivot we know: AffineRank {rowCount := n+1, columns := insert v (CoordinateSlice C p a)} = AffineRank {rowCount := n+1, columns := CoordinateSlice C p a} + 1
  -- So h_rank_le becomes: AffineRank {rowCount := n+1, columns := insert v (CoordinateSlice C p a)} ≤ AffineRank {rowCount := n+1, columns := C}
  -- But we need: AffineRank {rowCount := n+1, columns := CoordinateSlice C p a} + 1 ≤ ...
  -- Using h_pivot: AffineRank {rowCount := n+1, columns := CoordinateSlice C p a} + 1 = AffineRank {rowCount := n+1, columns := insert v (CoordinateSlice C p a)}
  -- So the target becomes: AffineRank {rowCount := n+1, columns := insert v (CoordinateSlice C p a)} ≤ AffineRank {rowCount := n+1, columns := C}
  -- which is exactly h_rank_le
  rw [← h_pivot]
  exact h_rank_le