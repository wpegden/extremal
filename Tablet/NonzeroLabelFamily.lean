import Tablet.LabelFamily

-- [TABLET NODE: NonzeroLabelFamily]
noncomputable def NonzeroLabelFamily
    (F : Type) [Field F] [Fintype F] : LabelFamily F 1 := by
-- BODY
  classical
  refine
    { labels := fun _ => Finset.univ.erase 0
      nonempty := ?_
      zero_not_mem := ?_
      pairwise_disjoint := ?_ }
  · intro i
    exact ⟨1, by simp⟩
  · intro i
    simp
  · intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
