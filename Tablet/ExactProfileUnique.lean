import Tablet.IsProfile

-- [TABLET NODE: ExactProfileUnique]
theorem ExactProfileUnique
    {F : Type} [Zero F] {s n : Nat}
    (L : LabelFamily F s) {k h : Fin s → Nat} {x : Fin n → F}
    (hk : IsProfile L k x) (hh : IsProfile L h x) :
    k = h := by
-- BODY
  classical
  funext i
  calc
    k i =
        ((Finset.univ.filter fun j => x j ∈ L.labels i).card) :=
      (hk.1 i).symm
    _ = h i := hh.1 i
