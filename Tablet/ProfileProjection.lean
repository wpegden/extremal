import Tablet.IsProfile
import Tablet.LabelFamily

-- [TABLET NODE: ProfileProjection]
theorem ProfileProjection {F : Type} [Field F] {s n t : Nat}
    (L : LabelFamily F s) (f : Fin t → Fin n) (hf : Function.Injective f)
    (x : Fin n → F) (k : Fin s → Nat) (hx : IsProfile L k x) :
    ∃ k' : Fin s → Nat,
      (∀ i, k' i ≤ k i) ∧ IsProfile L k' (fun j => x (f j)) := by
-- BODY
  sorry
