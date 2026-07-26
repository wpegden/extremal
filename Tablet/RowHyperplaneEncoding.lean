import Tablet.CoWeight
import Tablet.VectorFamily
import Mathlib.Data.Set.Card

-- [TABLET NODE: RowHyperplaneEncoding]
structure RowHyperplaneEncoding
    {F : Type} [Field F] (C : VectorFamily F) (r k : Nat) where
-- BODY
  selected : Fin r → Fin C.rowCount
  selected_injective : Function.Injective selected
  normal : Fin C.rowCount → Fin r → F
  selected_normal :
    ∀ a b, normal (selected a) b = if a = b then 1 else 0
  reconstruct :
    ∀ x ∈ C.columns, ∀ i,
      x i = ∑ j, normal i j * x (selected j)
  projection_injective :
    Function.Injective
      (fun x : C.columns => fun j => x.1 (selected j))
  trivial_le :
    Set.ncard {i : Fin C.rowCount | normal i = 0} ≤ k
  zero_count :
    ∀ x ∈ C.columns,
      Set.ncard {i : Fin C.rowCount | normal i = 0} +
          Set.ncard {i : Fin C.rowCount |
            normal i ≠ 0 ∧
              ∑ j, normal i j * x (selected j) = 0} =
        k
