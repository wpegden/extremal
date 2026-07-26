import Tablet.Preamble
import Mathlib.Data.Finset.Pi

-- [TABLET NODE: LabelFamily]
structure LabelFamily (F : Type) [Zero F] (s : Nat) where
-- BODY
  labels : Fin s → Finset F
  nonempty : ∀ i, (labels i).Nonempty
  zero_not_mem : ∀ i, 0 ∉ labels i
  pairwise_disjoint : ∀ ⦃i j⦄, i ≠ j → Disjoint (labels i) (labels j)
