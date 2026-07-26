import Tablet.Preamble
import Mathlib.Data.Finset.Pi

-- [TABLET NODE: CoWeight]
noncomputable def CoWeight {F : Type} [Zero F] {n : Nat} (x : Fin n → F) : Nat := by
-- BODY
  classical
  exact (Finset.univ.filter fun i => x i = 0).card
