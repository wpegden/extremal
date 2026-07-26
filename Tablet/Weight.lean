import Tablet.Preamble
import Mathlib.Data.Finset.Pi

-- [TABLET NODE: Weight]
noncomputable def Weight {F : Type} [Zero F] {n : Nat} (x : Fin n → F) : Nat := by
-- BODY
  classical
  exact (Finset.univ.filter fun i => x i ≠ 0).card
