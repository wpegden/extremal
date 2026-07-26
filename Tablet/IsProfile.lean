import Tablet.LabelFamily

-- [TABLET NODE: IsProfile]
noncomputable def IsProfile {F : Type} [Zero F] {s n : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat) (x : Fin n → F) : Prop := by
-- BODY
  classical
  exact
    (∀ i, ((Finset.univ.filter fun j => x j ∈ L.labels i).card = k i)) ∧
      ∀ j, x j = 0 ∨ ∃ i, x j ∈ L.labels i
