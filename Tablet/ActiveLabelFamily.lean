import Tablet.ActiveProfileReindex
import Tablet.LabelFamily

-- [TABLET NODE: ActiveLabelFamily]
noncomputable def ActiveLabelFamily {F : Type} [Zero F] {s : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat) :
    LabelFamily F (Fintype.card (ActiveProfileIndex k)) := by
-- BODY
  classical
  refine
    { labels := fun j => L.labels (ActiveProfileReindex k j).1
      nonempty := ?_
      zero_not_mem := ?_
      pairwise_disjoint := ?_ }
  · intro j
    exact L.nonempty (ActiveProfileReindex k j).1
  · intro j
    exact L.zero_not_mem (ActiveProfileReindex k j).1
  · intro i j hij
    apply L.pairwise_disjoint
    intro h
    apply hij
    apply (ActiveProfileReindex k).injective
    exact Subtype.ext h
