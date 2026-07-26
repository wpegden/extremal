import Tablet.IsProfile

-- [TABLET NODE: IsProfileUnion]
def IsProfileUnion {F : Type} [Zero F] {s n : Nat}
    (L : LabelFamily F s) (S : Set (Fin s → Nat)) (x : Fin n → F) : Prop :=
-- BODY
  ∃ k ∈ S, IsProfile L k x
