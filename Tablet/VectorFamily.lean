import Tablet.Preamble
import Mathlib.Data.Finset.Pi

-- [TABLET NODE: VectorFamily]
structure VectorFamily (F : Type) where
-- BODY
  rowCount : Nat
  columns : Finset (Fin rowCount → F)
